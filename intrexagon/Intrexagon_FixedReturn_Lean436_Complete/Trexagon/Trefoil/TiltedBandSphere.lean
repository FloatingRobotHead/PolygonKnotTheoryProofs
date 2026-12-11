import TrexagonCompat
import Trefoil.TiltedRail

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private noncomputable def tilt (c h : ℝ) (v : ℂ) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun := fun p => (p.1,p.2+(h*(p.1-c)) • v)
  invFun := fun p => (p.1,p.2-(h*(p.1-c)) • v)
  left_inv := fun p => Prod.ext rfl (add_sub_cancel_right ..)
  right_inv := fun p => Prod.ext rfl (sub_add_cancel ..)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem transverse_sphere_of_marked_regular_level (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {S : Set Space} {k r : ℝ}
    (nk : k≠0) (small : |k|<1/4) (recovery : railClosure D O k=S)
    {A : Bool → AddCircle (3:ℝ) → Space} {e : Bool} (surgery : bandSmoothing (D ∘ chordBand k) S=range (A false) ∪ range (A true))
    (keep : ∀ b, IsCompact (range (A b)))
    (tip : ∀ b, D ((MarkedCrossingChart.face b).val,0)∈range (A b))
    (W : Space ≃ₜ Space) (inside : ∀ x∈range (A e), ‖W x‖<r) (out : ∀ x∈range (A (!e)), r<‖W x‖)
    (span : SpanningBandIntersection (D.trans W) k r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D p)‖) L ((span.arc 0).1.val,0))
    (regular : L≠0) :
    ∃ P : TransverseBandSphere D k S, P.radius=r ∧ (P.spanning.arc 0).1=(span.arc 0).1 ∧
      (∀ x∈range (A e), ‖P.chart x‖<P.radius) ∧ (∀ x∈range (A (!e)), P.radius<‖P.chart x‖) := by
  subst S
  let c := (span.arc 0).1
  let f (p : ℝ × ℂ) := ‖W (D p)‖
  have cf : Continuous f := (D.trans W).continuous.norm
  have hit (z : Time) : f (z.val,0)=r ↔ z=c := by
    simpa [f,c,boundaryRail,chordBand,mem_sphere_zero_iff_norm] using! span.rail_hits nk z false
  have root := (hit c).mpr rfl
  have order : (f (0,0)<r ∧ r<f (1,0)) ∨ (f (1,0)<r ∧ r<f (0,0)) := by
    have lo := inside _ (tip e)
    have hi := out _ (tip (!e))
    cases e
    · exact .inr ⟨lo,hi⟩
    · exact .inl ⟨lo,hi⟩
  have hc : c.val∈Ioo (0:ℝ) 1 := by
    rcases order with h|h
    · exact ⟨lt_of_le_of_ne c.property.1 (fun eq => h.1.ne (eq ▸ root)),
        lt_of_le_of_ne c.property.2 (fun eq => h.2.ne' (eq ▸ root))⟩
    · exact ⟨lt_of_le_of_ne c.property.1 (fun eq => h.2.ne' (eq ▸ root)),
        lt_of_le_of_ne c.property.2 (fun eq => h.1.ne (eq ▸ root))⟩
  obtain ⟨v,levels⟩ := small_tilt_at_regular_level f cf root order
    (fun z hz h => congrArg Subtype.val ((hit ⟨z,hz⟩).mp h)) der regular
  let Q (h : ℝ) := D.symm.trans ((tilt c.val h v).trans (D.trans W))
  have value (h : ℝ) (p : ℝ × ℂ) : Q h (D p)=W (D (tilt c.val h v p)) := by simp [Q]
  have zero (x : Space) : Q 0 x=W x := by simp [Q,tilt]
  have family : Continuous (fun p : ℝ × Space => ‖Q p.1 p.2‖) := by
    change Continuous (fun p : ℝ × Space => ‖W (D ((D.symm p.2).1,(D.symm p.2).2+
      (p.1*((D.symm p.2).1-c.val)) • v))‖)
    fun_prop
  have inner : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x∈range (A e), ‖Q h x‖<r := by
    apply (keep e).eventually_forall_of_forall_eventually
    intro x hx; exact family.continuousAt.eventually_lt_const (by simpa only [zero] using! inside x hx)
  have outer : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x∈range (A (!e)), r<‖Q h x‖ := by
    apply (keep (!e)).eventually_forall_of_forall_eventually
    intro x hx; exact family.continuousAt.eventually_const_lt (by simpa only [zero] using! out x hx)
  obtain ⟨h,⟨uniq,column⟩,left,right⟩ := (levels.and ((inner.and outer).filter_mono nhdsWithin_le_nhds)).exists
  have smooth : ContDiff ℝ 1 (tilt c.val h v) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℂ => (p.1,p.2+(h*(p.1-c.val)) • v))
    fun_prop
  let axis (z : ℝ) : ℝ × ℂ := (z,0)
  have atC : tilt c.val h v (c.val,0)=(c.val,0) := by simp [tilt]
  have axisD : HasDerivAt axis (1,0) c.val := (hasDerivAt_id _).prodMk (hasDerivAt_const _ (0:ℂ))
  have tiltedD : HasDerivAt (fun z : ℝ => tilt c.val h v (axis z)) (1,h • v) c.val := by
    have slope := ((hasDerivAt_id c.val).sub_const c.val).const_mul h
    change HasDerivAt (fun z : ℝ => (z,(0:ℂ)+(h*(z-c.val)) • v)) _ _
    simpa only [zero_add,mul_one,id_eq] using! (hasDerivAt_id c.val).prodMk (slope.smul_const v)
  have td := smooth.contDiffAt.hasStrictFDerivAt_fderiv (x:=(c.val,0)) (by norm_num)
  have along := (td.hasFDerivAt.comp_hasDerivAt c.val axisD).unique tiltedD
  have derivative := ((show HasStrictFDerivAt f L (tilt c.val h v (c.val,0)) from atC.symm ▸ der).comp _ td)
  have actual : HasStrictFDerivAt (fun p => ‖Q h (D p)‖) (L.comp (fderiv ℝ (tilt c.val h v) (c.val,0))) (c.val,0) := by
    simpa only [value,f] using! derivative
  have one (z : Time) : ‖Q h (D (z.val,0))‖=r ↔ z.val=c.val := by
    rw [value]; change f (z.val,(0:ℂ)+(h*(z.val-c.val)) • v)=r ↔ _; simpa only [zero_add] using! uniq z.val z.property
  have clear (x) (hx : x∈bandSmoothing (D ∘ chordBand k) (railClosure D O k)) : ‖Q h x‖≠r := by
    rw [surgery] at hx
    have choice : x∈range (A e) ∨ x∈range (A (!e)) := by cases e <;> simp_all only [Bool.not_false,Bool.not_true,mem_union,or_comm]
    exact choice.elim (fun i => (left x i).ne) (fun o => (right x o).ne')
  have rp := (norm_nonneg _).trans_lt (inside _ (tip e))
  obtain ⟨P,rad,same,point⟩ := band_sphere_of_single_rail D O outside nk small hc (Q h) rp clear one actual
    (by change L ((fderiv ℝ (tilt c.val h v) (c.val,0)) (1,0))≠0; rwa [along])
  rw [surgery] at same
  have inLink (b : Bool) : range (A b) ⊆ range (A false) ∪ range (A true) := by
    cases b
    · exact subset_union_left
    · exact subset_union_right
  exact ⟨P,rad,Subtype.ext point,fun x hx => by rw [rad,same (inLink e hx)]; exact left x hx,
    fun x hx => by rw [rad,same (inLink (!e) hx)]; exact right x hx⟩

theorem transverse_sphere_of_regular_ambient_level (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {S : Set Space} {k r : ℝ}
    (nk : k≠0) (small : |k|<1/4) (recovery : railClosure D O k=S)
    {A : Bool → AddCircle (3:ℝ) → Space} {e : Bool} (band : StandardBandSum S (D ∘ chordBand k) A e)
    (W : Space ≃ₜ Space) (inside : ∀ x∈range (A e), ‖W x‖<r) (out : ∀ x∈range (A (!e)), r<‖W x‖)
    (span : SpanningBandIntersection (D.trans W) k r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D p)‖) L ((span.arc 0).1.val,0))
    (regular : L≠0) :
    ∃ P : TransverseBandSphere D k S, P.radius=r ∧ (P.spanning.arc 0).1=(span.arc 0).1 ∧
      (∀ x∈range (A e), ‖P.chart x‖<P.radius) ∧ (∀ x∈range (A (!e)), P.radius<‖P.chart x‖) := by
  exact transverse_sphere_of_marked_regular_level D O outside nk small recovery band.forward_surgery
    (fun b => isCompact_range (band.circles_embedded b).continuous)
    (fun b => by simpa [chordBand] using! (band.short_sides b (MarkedCrossingChart.face b,0)).mpr rfl)
    W inside out span der regular

theorem norm_submersion_of_material_chart (f : (ℝ × ℂ) → Space) {x : ℝ × ℂ}
    (T : (ℝ × ℂ) ≃L[ℝ] Space) (d : HasStrictFDerivAt f (T : (ℝ × ℂ) →L[ℝ] Space) x)
    (nz : f x ≠ 0) :
    ∃ L : (ℝ × ℂ) →L[ℝ] ℝ, L≠0 ∧ HasStrictFDerivAt (fun p => ‖f p‖) L x := by
  let y := f x
  let N := fderiv ℝ (fun q : Space => ‖q‖) y
  have dn : HasStrictFDerivAt (fun q : Space => ‖q‖) N y :=
    (contDiffAt_norm ℝ (n:=1) nz).hasStrictFDerivAt_fderiv (by norm_num)
  have path : HasDerivAt (fun s : ℝ => s • y) y 1 := by simpa using! (hasDerivAt_id (1:ℝ)).smul_const y
  have nr : HasDerivAt (fun s : ℝ => ‖s • y‖) ‖y‖ 1 := by
    apply (show HasDerivAt (fun s : ℝ => s*‖y‖) ‖y‖ 1 from by simpa using! (hasDerivAt_id (1:ℝ)).mul_const ‖y‖).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show 0<(1:ℝ) from one_pos)] with s hs
    rw [norm_smul,Real.norm_of_nonneg hs.le]
  have atOne : HasFDerivAt (fun q : Space => ‖q‖) N ((1:ℝ) • y) := by simpa using! dn.hasFDerivAt
  have radial := (atOne.comp_hasDerivAt 1 path).unique nr
  refine ⟨N.comp (T : (ℝ × ℂ) →L[ℝ] Space),?_,dn.comp _ d⟩
  intro zero
  have vanishes := DFunLike.congr_fun zero (T.symm y)
  change N (T (T.symm y))=0 at vanishes
  rw [T.apply_symm_apply,radial] at vanishes
  exact nz (norm_eq_zero.mp vanishes)

open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem compatible_spheres_of_regular_spanning {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) (e : Bool)
    (spanning : ∀ᶠ s in 𝓝[≠] E.b, StandardBandSum (E.D.family s)
      (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) e →
      ∃ (W : Space ≃ₜ Space) (r : ℝ),
        (∀ x∈range (C.smoothingCircle s e), ‖W x‖<r) ∧
        (∀ x∈range (C.smoothingCircle s (!e)), r<‖W x‖) ∧
        ∃ span : SpanningBandIntersection ((C.box s).trans W) (C.height s) r,
        ∃ T : (ℝ × ℂ) ≃L[ℝ] Space,
          HasStrictFDerivAt (fun p => W (C.box s p)) (T : (ℝ × ℂ) →L[ℝ] Space) ((span.arc 0).1.val,0)) :
    CompatibleSliceSpheres C e := by
  apply compatible_spheres_of_standard_sums C g e
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [spanning,C.local_tangle,(small.and C.original_exterior_near).filter_mono nhdsWithin_le_nhds]
    with s build model conditions
  intro band
  obtain ⟨W,r,inside,out,span,T,chart⟩ := build band
  let c := (span.arc 0).1
  have meets : ‖W (C.box s (c.val,0))‖=r := by
    simpa [c,boundaryRail,chordBand,mem_sphere_zero_iff_norm] using! (span.rail_hits (nonzero_of_model model) c false).mpr rfl
  have positive := (norm_nonneg _).trans_lt (inside _ (mem_range_self (0 : AddCircle (3:ℝ))))
  have nz : W (C.box s (c.val,0))≠0 := by rintro zero; rw [zero,norm_zero] at meets; exact positive.ne meets
  obtain ⟨L,nL,level⟩ := norm_submersion_of_material_chart _ T chart nz
  obtain ⟨P,_⟩ := transverse_sphere_of_regular_ambient_level (C.box s) (cylinderExterior (C.box s) (E.D.family s))
    (fun _ hp => hp.2) (nonzero_of_model model) conditions.1 conditions.2.2.1 band W inside out span level nL
  exact (physical_sphere_iff_band_sphere band.forward_surgery).mpr ⟨P⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
