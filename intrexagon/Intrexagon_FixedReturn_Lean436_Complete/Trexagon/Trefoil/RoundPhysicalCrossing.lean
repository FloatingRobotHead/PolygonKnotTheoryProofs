import TrexagonCompat
import Trefoil.RoundRailGeometry
import Trefoil.IsolatedBandSphere

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private nonzero_of_model from Trefoil.IsolatedBandSphere
open private railClosure_image from Trefoil.RegularBandSphere

open private fullStrand from Trefoil.FullBandSpanningArc

noncomputable def bandMaterialFrame (k : ℝ) (u : Time) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun := bandMaterialCoordinates k u
  invFun p := (p.1,p.2-u.val • fullStrand k p.1)
  left_inv p := by simp [bandMaterialCoordinates]
  right_inv p := by simp [bandMaterialCoordinates]
  continuous_toFun := by unfold bandMaterialCoordinates; fun_prop
  continuous_invFun := by fun_prop

private theorem continuous_material_inverse (u : Time) :
    Continuous (fun p : ℝ × (ℝ × ℂ) => (bandMaterialFrame p.1 u).symm p.2) := by
  let clip := projIcc (0:ℝ) 1 zero_le_one
  have cc : Continuous clip := (LipschitzWith.projIcc zero_le_one).continuous
  let x (p : ℝ × (ℝ × ℂ)) := 1-2*(clip p.2.1).val
  have cx : Continuous x := continuous_const.sub (continuous_const.mul
    (continuous_subtype_val.comp (cc.comp (continuous_fst.comp continuous_snd))))
  have cv : Continuous (fun p : ℝ × (ℝ × ℂ) => fullStrand p.1 p.2.1) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((cx.div_const 2).prodMk (continuous_fst.mul (continuous_const.sub (cx.pow 2))))
  exact (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).sub
    ((continuous_const (y := u.val)).smul cv))

set_option maxHeartbeats 1000000 in

theorem crossing_of_central_material_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (u : Time) (A : (ℝ × ℂ) ≃ₜ Space) {r c : ℝ} (rp : 0<r) (e : Bool)
    (inside : ∀ x∈C.componentTrace E.b e, ‖A ((bandMaterialFrame 0 u).symm ((C.box E.b).symm x))‖<r)
    (outside : ∀ x∈C.componentTrace E.b (!e), r<‖A ((bandMaterialFrame 0 u).symm ((C.box E.b).symm x))‖)
    (hc : c∈Ioo (0:ℝ) 1) (unique : ∀ z : Time, ‖A (z.val,0)‖=r ↔ z.val=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (regular : HasStrictFDerivAt (fun p => ‖A p‖) L (c,0))
    (trans : L (1,0)≠0) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  let coord (s : ℝ) := (bandMaterialFrame (C.height s) u).symm.trans A
  let W (s : ℝ) := (C.box s).symm.trans (coord s)
  have cf : Continuous (fun q : ℝ × Space => W q.1 q.2) := by
    let h (q : ℝ × Space) := (C.height q.1,(C.box q.1).symm q.2)
    have ch : Continuous h := (C.height.continuous.comp continuous_fst).prodMk C.inverse
    change Continuous (A ∘ ((fun p : ℝ × (ℝ × ℂ) => (bandMaterialFrame p.1 u).symm p.2) ∘ h))
    exact A.continuous.comp ((continuous_material_inverse u).comp (f:=h) ch)
  have atCenter (x : Space) : W E.b x=A ((bandMaterialFrame 0 u).symm ((C.box E.b).symm x)) := by
    change A ((bandMaterialFrame (C.height E.b) u).symm _)=_
    rw [C.atEvent.1]
    rfl
  have asOpen : MapsTo (W E.b) (C.componentTrace E.b e) (ball 0 r) :=
    fun x hx => mem_ball_zero_iff.mpr (by rw [atCenter]; exact inside x hx)
  have asClosed : MapsTo (W E.b) (C.componentTrace E.b (!e)) (closedBall 0 r)ᶜ :=
    fun x hx insideBall => (not_le_of_gt (show r<‖W E.b x‖ by rw [atCenter]; exact outside x hx))
      (mem_closedBall_zero_iff.mp insideBall)
  have safe := C.moving_sphere_on_components W cf r e asOpen asClosed
  obtain ⟨U,hU,compare⟩ := C.resolution_on_original_exterior true fan
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have data := ((safe.and (C.original_exterior_near.and small)).filter_mono nhdsWithin_le_nhds).and C.local_tangle
  refine ⟨_,inter_mem hU data,?_⟩
  rintro s ⟨su,⟨ss,⟨comp,closure,exterior⟩,sk⟩,modelS⟩ sb t ⟨tu,⟨_,_,tk⟩,modelT⟩ bt
  have neg : Relative 0 (crossingStrand (C.height s)) 0 (halfTurn false) {0,1} := by
    simpa [not_lt_of_ge sb.le] using! modelS
  have pos : Relative 0 (crossingStrand (C.height t)) 0 (halfTurn true) {0,1} := by
    simpa [bt] using! modelT
  let O := cylinderExterior (C.box s) (E.D.family s)
  have off (x) (hx : x∈bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)) : ‖W s x‖≠r := by
    rw [ss.2.2 sb.ne] at hx
    have one {z} (h : z∈C.componentTrace s e) := (mem_ball_zero_iff.mp (ss.1 h)).ne
    have two {z} (h : z∈C.componentTrace s (!e)) : ‖W s z‖≠r :=
      (lt_of_not_ge (fun le => ss.2.1 h (mem_closedBall_zero_iff.mpr le))).ne'
    cases e <;> rcases hx with h|h
    · exact one h
    · exact two h
    · exact two h
    · exact one h
  have inCoords (p : ℝ × ℂ) : W s (C.box s p)=coord s p := congrArg (coord s) ((C.box s).symm_apply_apply _)
  have chart (p : ℝ × ℂ) : coord s (bandMaterialCoordinates (C.height s) u p)=A p :=
    congrArg A ((bandMaterialFrame (C.height s) u).symm_apply_apply p)
  have move := isotopic_crossing_of_transverse_material_line u (coord s) O comp (nonzero_of_model neg) sk tk neg pos rp hc
    (fun z => by rw [chart]; exact unique z)
    (fun z face u => by rw [←inCoords]; exact off _ (.inr ⟨(z,u),face,rfl⟩))
    (fun p hp => ⟨hp.2,by rw [←inCoords]; exact off _ (exterior ⟨p,hp,rfl⟩)⟩) (by simpa only [chart] using! regular) trans
  let back := (coord s).symm.trans (C.box s)
  have recover (j : ℝ) : back '' railClosure (coord s) O j=railClosure (C.box s) O j := by
    rw [railClosure_image]
    exact congrArg (fun D => railClosure D O j) (Homeomorph.ext (fun x => congrArg (C.box s) ((coord s).symm_apply_apply x)))
  have physical := CurvedModel.ambient_image back move
  rw [recover,recover,closure] at physical
  exact physical.trans (compare s su t tu _ pos pos)

theorem crossing_of_central_rail_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (A : (ℝ × ℂ) ≃ₜ Space) {r c : ℝ} (rp : 0<r) (e : Bool)
    (inside : ∀ x∈C.componentTrace E.b e, ‖A ((C.box E.b).symm x)‖<r)
    (outside : ∀ x∈C.componentTrace E.b (!e), r<‖A ((C.box E.b).symm x)‖)
    (hc : c∈Ioo (0:ℝ) 1) (unique : ∀ z : Time, ‖A (z.val,0)‖=r ↔ z.val=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (regular : HasStrictFDerivAt (fun p => ‖A p‖) L (c,0))
    (trans : L (1,0)≠0) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  have zero (p : ℝ × ℂ) : (bandMaterialFrame 0 (0 : Time)).symm p=p := by
    change (p.1,p.2-(0:ℝ) • _)=p
    simp
  exact crossing_of_central_material_sphere C fan 0 A rp e
    (fun x hx => by rw [zero]; exact inside x hx)
    (fun x hx => by rw [zero]; exact outside x hx) hc unique regular trans

theorem crossing_of_round_separation {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (V : (ℝ × ℂ) ≃L[ℝ] Space) (o : Space) {r : ℝ} (rp : 0<r) (e : Bool)
    (inside : ∀ x∈C.componentTrace E.b e, ‖V ((C.box E.b).symm x)-o‖<r)
    (outside : ∀ x∈C.componentTrace E.b (!e), r<‖V ((C.box E.b).symm x)-o‖) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  let A := V.toHomeomorph.trans (Homeomorph.subRight o)
  have onCap (s : ℝ) (label : Bool) : C.box s ((MarkedCrossingChart.face label).val,0)∈C.componentTrace s label :=
    .inr ⟨0,by simp [MarkedCrossingChart.endCap]⟩
  have axis : (‖V (0,0)-o‖<r ∧ r<‖V (1,0)-o‖) ∨
      (r<‖V (0,0)-o‖ ∧ ‖V (1,0)-o‖<r) := by
    have low := inside _ (onCap E.b e)
    have high := outside _ (onCap E.b (!e))
    simp only [Homeomorph.symm_apply_apply] at low high
    cases e
    · exact .inr ⟨high,low⟩
    · exact .inl ⟨low,high⟩
  obtain ⟨c,hc,unique,L,regular,trans⟩ := round_sphere_on_affine_rail V o rp axis
  exact crossing_of_central_rail_sphere C fan A rp e inside outside hc unique regular trans

end
end Trefoil.OneHole.Extraction
