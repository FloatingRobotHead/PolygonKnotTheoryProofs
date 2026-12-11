import TrexagonCompat
import Trefoil.SplitBandLevelComponent
import Mathlib.Analysis.Calculus.DSlope

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc
open private railClosure_image from Trefoil.RegularBandSphere
open private nonzero_of_model from Trefoil.IsolatedBandSphere

private theorem third_zero {f : ℝ → ℝ} (cf : Continuous f) (neg : f 0<0) (pos : 0<f 1)
    {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (ab : a≠b) (fa : f a=0) (fb : f b=0)
    (da : DifferentiableAt ℝ f a) (na : deriv f a≠0) (db : DifferentiableAt ℝ f b) (nb : deriv f b≠0) :
    ∃ x∈Ioo (0:ℝ) 1, f x=0 ∧ x≠a ∧ x≠b := by
  let g (x : ℝ) := (dslope f a x-dslope f b x)/(a-b)
  have ca (t) (diff : DifferentiableAt ℝ f t) : Continuous (dslope f t) :=
    continuous_iff_continuousAt.mpr (fun x => by
      rcases eq_or_ne x t with rfl|ne
      · exact continuousAt_dslope_same.mpr diff
      · exact (continuousAt_dslope_of_ne ne).mpr cf.continuousAt)
  have cg : Continuous g := ((ca a da).sub (ca b db)).div_const _
  have formula {x : ℝ} (xa : x≠a) (xb : x≠b) : g x=f x/((x-a)*(x-b)) := by
    simp only [g,dslope_of_ne f xa,dslope_of_ne f xb,slope_def_field,fa,fb,sub_zero]
    field_simp [sub_ne_zero.mpr xa,sub_ne_zero.mpr xb,sub_ne_zero.mpr ab] <;> ring
  have g0 : g 0<0 := by
    rw [formula ha.1.ne hb.1.ne]
    exact div_neg_of_neg_of_pos neg (mul_pos_of_neg_of_neg (sub_neg.mpr ha.1) (sub_neg.mpr hb.1))
  have g1 : 0<g 1 := by
    rw [formula ha.2.ne' hb.2.ne']; exact div_pos pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2))
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc zero_le_one cg.continuousOn ⟨g0.le,g1.le⟩
  have xa : x≠a := by
    rintro rfl
    simpa [g,dslope_same,dslope_of_ne f ab,slope_def_field,fa,fb,na,sub_ne_zero.mpr ab] using! h
  have xb : x≠b := by
    rintro rfl
    simpa [g,dslope_same,dslope_of_ne f ab.symm,slope_def_field,fa,fb,nb,sub_ne_zero.mpr ab] using! h
  rw [formula xa xb] at h
  have fx := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (sub_ne_zero.mpr xa) (sub_ne_zero.mpr xb))
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (fun eq => neg.ne (eq.symm ▸ fx)),lt_of_le_of_ne hx.2 (fun eq => pos.ne' (eq ▸ fx))⟩,fx,xa,xb⟩

theorem three_intersections_on_regular_band_graphs {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b) :
    ∀ᶠ s in 𝓝[<] E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ), 0<r →
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      ∀ u : C(ℝ,Time), let R := fun p : ℝ × ℂ => ‖W (C.box s (bandMaterialCoordinates (C.height s) (u p.1) p))‖
        (∀ x∈Ioo (0:ℝ) 1, R (x,0)=r → ∃ L : (ℝ × ℂ) →L[ℝ] ℝ, HasStrictFDerivAt R L (x,0) ∧ L (1,0)≠0) →
        ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1, ∃ z∈Ioo (0:ℝ) 1,
          x≠y ∧ x≠z ∧ y≠z ∧ R (x,0)=r ∧ R (y,0)=r ∧ R (z,0)=r := by
  classical
  obtain ⟨U,nb,compare⟩ := C.resolution_on_original_exterior true fan
  have left : 𝓝[<] E.b≤𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have right : 𝓝[>] E.b≤𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have turns : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.p E.q := isOpen_Ioo.mem_nhds ⟨E.times.2.2.1,E.times.2.2.2.1⟩
  have inU : ∀ᶠ t in 𝓝[>] E.b, t∈U := right nb
  obtain ⟨t,htU,modelT,tk,winT,bt⟩ := (inU.and ((C.local_tangle.filter_mono right).and
    ((small.filter_mono (nhdsWithin_le_nhds (s:=Ioi E.b))).and
    ((turns.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)))).exists
  have plus : Relative 0 (crossingStrand (C.height t)) 0 (halfTurn true) {0,1} := by simpa [bt] using! modelT
  filter_upwards [left nb,C.local_tangle.filter_mono left,small.filter_mono nhdsWithin_le_nhds,
    turns.filter_mono nhdsWithin_le_nhds,C.original_exterior_near.filter_mono nhdsWithin_le_nhds,
    C.smoothingCircles_bandSurgery.filter_mono left,C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s su model sk win original surgery traces sb
  intro W r rp inside outside u
  dsimp only
  intro regular
  let D := C.box s
  let k := C.height s
  let R (p : ℝ × ℂ) := ‖W (D (bandMaterialCoordinates k (u p.1) p))‖
  let f (x : ℝ) := r-R (x,0)
  have cf : Continuous f := by
    dsimp [f,R,bandMaterialCoordinates]; fun_prop
  have along (z v : Time) : bandMaterialCoordinates k v (z.val,0)=chordBand k (z,v) := by
    unfold bandMaterialCoordinates chordBand
    simp only [zero_add,Complex.real_smul,fullStrand,ContinuousMap.comp_apply,ContinuousMap.coe_mk,projIcc_val]
  have tip (e : Bool) (v : Time) : D (chordBand k (MarkedCrossingChart.face e,v))∈range (C.smoothingCircle s e) := by
    rw [(traces.1 e).2]; exact .inr ⟨v,rfl⟩
  have val0 : R (0,0)=‖W (D (chordBand k (0,u 0)))‖ := congrArg (fun p => ‖W (D p)‖) (along 0 _)
  have val1 : R (1,0)=‖W (D (chordBand k (1,u 1)))‖ := congrArg (fun p => ‖W (D p)‖) (along 1 _)
  have neg : f 0<0 := sub_neg.mpr (val0.symm ▸ lt_of_not_ge (fun h => outside (tip true _) (mem_closedBall_zero_iff.mpr h)))
  have pos : 0<f 1 := sub_pos.mpr (val1.symm ▸ mem_ball_zero_iff.mp (inside (tip false _)))
  obtain ⟨x,hx,fx⟩ := intermediate_value_Icc zero_le_one cf.continuousOn ⟨neg.le,pos.le⟩
  have inner {z} (hz : z∈Icc (0:ℝ) 1) (eq : f z=0) : z∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hz.1 (fun e => neg.ne (e.symm ▸ eq)),lt_of_le_of_ne hz.2 (fun e => pos.ne' (e ▸ eq))⟩
  have atLevel {z : ℝ} (eq : f z=0) : R (z,0)=r := (sub_eq_zero.mp eq).symm
  have two : ∃ y∈Icc (0:ℝ) 1, f y=0 ∧ y≠x := by
    apply Classical.byContradiction
    intro lack
    have unique (z : Time) : R (z.val,0)=r ↔ z.val=x := by
      constructor
      · exact fun h => Classical.byContradiction (fun ne => lack ⟨z.val,z.property,sub_eq_zero.mpr h.symm,ne⟩)
      · rintro h; rw [h]; exact atLevel fx
    obtain ⟨L,der,trans⟩ := regular x (inner hx fx) (atLevel fx)
    have minus : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1} := by
      simpa only [k, decide_eq_false (not_lt_of_ge (le_of_lt (show s < E.b from sb)))] using! model
    let O := cylinderExterior D (E.D.family s)
    have off (p) (hp : p∈bandSmoothing (D ∘ chordBand k) (E.D.family s)) : ‖W p‖≠r := by
      change p∈bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) at hp
      rw [surgery] at hp
      exact hp.elim (fun a => (mem_ball_zero_iff.mp (inside a)).ne) (fun a => (lt_of_not_ge
        (fun h => outside a (mem_closedBall_zero_iff.mpr h))).ne')
    have move := isotopic_crossing_of_transverse_material_graph u (D.trans W) O original.1
      (nonzero_of_model minus) sk tk minus plus rp (inner hx fx) unique
      (fun z hz v => off _ (.inr ⟨(z,v),hz,rfl⟩)) (fun p hp => ⟨hp.2,off _ (original.2.2 ⟨p,hp,rfl⟩)⟩) der trans
    have recover (k' : ℝ) : W.symm '' railClosure (D.trans W) O k'=railClosure D O k' := by
      rw [railClosure_image]
      exact congrArg (fun U => railClosure U O k') (Homeomorph.ext (fun p => W.symm_apply_apply (D p)))
    have physical := CurvedModel.ambient_image W.symm move
    rw [recover,recover,original.2.1] at physical
    exact E.after t ⟨bt,winT.2⟩ ((physical.trans (compare s su t htU _ plus plus)).symm.trans (E.before s ⟨win.1,sb⟩))
  obtain ⟨y,hy,fy,yx⟩ := two
  have reg {z : ℝ} (hz : z∈Icc (0:ℝ) 1) (zero : f z=0) : DifferentiableAt ℝ f z ∧ deriv f z≠0 := by
    obtain ⟨L,der,nz⟩ := regular z (inner hz zero) (atLevel zero)
    have path : HasDerivAt (fun y : ℝ => (y,(0:ℂ))) (1,0) z := (hasDerivAt_id z).prodMk (hasDerivAt_const z (0:ℂ))
    have d : HasDerivAt f (-L (1,0)) z := by simpa [f,R,D,k] using! (der.hasFDerivAt.comp_hasDerivAt z path).const_sub r
    exact ⟨d.differentiableAt,d.deriv ▸ neg_ne_zero.mpr nz⟩
  obtain ⟨z,hz,fz,zx,zy⟩ := third_zero cf neg pos (inner hx fx) (inner hy fy) yx.symm fx fy (reg hx fx).1 (reg hx fx).2 (reg hy fy).1 (reg hy fy).2
  exact ⟨x,inner hx fx,y,inner hy fy,z,hz,yx.symm,zx.symm,zy.symm,atLevel fx,atLevel fy,atLevel fz⟩

end
end Trefoil.OneHole.Extraction
