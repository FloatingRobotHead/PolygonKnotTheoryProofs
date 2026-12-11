import TrexagonCompat
import Trefoil.PhysicalInsetReduction

namespace Trefoil.Tangle.BandTrim
open Set Filter Topology
open scoped Topology
noncomputable section
open private straightCoordinates strandExtension strandExtension_ne from Trefoil.OrdinaryBandCollar

noncomputable def material (k : ℝ) (hk : k≠0) (d : Time) (sm : d.val<1/2) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
  (axial d.val (far d).val (ordered sm)).trans (straightCoordinates k hk)

theorem material_on_square {k : ℝ} (hk : k≠0) (d : Time) (sm : d.val<1/2) (q : Time × Time) :
    material k hk d sm (coord q)=chordBand k (core d sm q) := rfl

theorem material_axis {k : ℝ} (hk : k≠0) (d : Time) (sm : d.val<1/2) (q : Time × Time) :
    material k hk d sm (q.1.val,0)=((core d sm q).1.val,0) := by
  refine Prod.ext rfl ?_
  exact zero_mul _

private theorem strand_smooth (k : ℝ) : ContDiff ℝ 1 (strandExtension k) := by
  change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘ fun z : ℝ => ((1-2*z)/2,k*(1-(1-2*z)^2)))
  exact Complex.equivRealProdCLM.symm.contDiff.comp (by simp only [div_eq_mul_inv]; fun_prop)

theorem material_smooth {k : ℝ} (hk : k≠0) (d : Time) (sm : d.val<1/2) :
    ContDiff ℝ 1 (material k hk d sm) ∧ ContDiff ℝ 1 (material k hk d sm).symm := by
  let A := axial d.val (far d).val (ordered sm)
  let J := straightCoordinates k hk
  have ca : ContDiff ℝ 1 A := by
    change ContDiff ℝ 1 (fun p : ℝ × ℂ => (d.val+((far d).val-d.val)*p.1,p.2))
    fun_prop
  have ci : ContDiff ℝ 1 A.symm := by
    change ContDiff ℝ 1 (fun p : ℝ × ℂ => ((p.1-d.val)/((far d).val-d.val),p.2))
    simp only [div_eq_mul_inv]
    fun_prop
  have cs := (strand_smooth k).comp (contDiff_fst (F:=ℂ))
  have cj : ContDiff ℝ 1 J := contDiff_fst.prodMk (contDiff_snd.mul cs)
  have cb : ContDiff ℝ 1 J.symm := by
    change ContDiff ℝ 1 (fun p : ℝ × ℂ => (p.1,p.2/strandExtension k p.1))
    simp only [div_eq_mul_inv]
    exact contDiff_fst.prodMk (contDiff_snd.mul (cs.inv (fun p => strandExtension_ne hk p.1)))
  exact ⟨cj.comp ca,ci.comp cb⟩

theorem material_regular_level {k : ℝ} (hk : k≠0) {d : Time} {sm : d.val<1/2}
    (f : (ℝ × ℂ) → ℝ) (q : Time × Time) {L : (ℝ × ℂ) →L[ℝ] ℝ}
    (h : HasStrictFDerivAt (fun p => f (material k hk d sm p)) L (q.1.val,0)) (nz : L≠0) :
    ∃ L' : (ℝ × ℂ) →L[ℝ] ℝ, HasStrictFDerivAt f L' ((core d sm q).1.val,0) ∧ L'≠0 := by
  let J := material k hk d sm
  let p : ℝ × ℂ := (q.1.val,0)
  have axis : J p=((core d sm q).1.val,0) := material_axis hk d sm q
  obtain ⟨cj,ci⟩ := material_smooth hk d sm
  have db := ci.contDiffAt (x:=J p) |>.hasStrictFDerivAt_fderiv (by norm_num)
  have der : HasStrictFDerivAt f (L.comp (fderiv ℝ J.symm (J p))) (J p) := by
    have h' : HasStrictFDerivAt (fun v => f (J v)) L (J.symm (J p)) := by rwa [J.symm_apply_apply]
    simpa only [J.apply_symm_apply] using! h'.comp (J p) db
  rw [←axis]
  refine ⟨_,der,?_⟩
  intro zero
  have back := der.comp p (cj.contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
  apply nz
  have equal := h.hasFDerivAt.unique back.hasFDerivAt
  simpa only [zero,ContinuousLinearMap.zero_comp] using! equal

end
end Trefoil.Tangle.BandTrim
