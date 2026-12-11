import LocalizedPlaneGerms
import CompactChartMotion
import StripNeighborhood
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.MetricSpace.Thickening
namespace KnotRemanence.MarkedPlane
open Set Filter Metric Topology CompactChartMotion
open scoped NNReal
noncomputable section
abbrev P := ProjectionPlane

private theorem shrink_step {K : Set P} (hk : IsCompact K) {p : P} (hp : p∈K)
    {U : Set P} (uo : IsOpen U) (ku : K ⊆ U) :
    ∃ (H : AmbientIsotopy P) (V : Set P) (s : ℝ), IsCompact V ∧ V ⊆ U ∧ Supported H V ∧
      0<s ∧ s<1 ∧ ∀ x∈K, H.homeomorph 1 x = (1-s) • p+s • x := by
  classical
  obtain ⟨δ,dp,subset⟩ := hk.exists_cthickening_subset_open uo ku
  let V := cthickening δ K
  have kv : K ⊆ V := self_subset_cthickening _
  obtain ⟨r,rp,size⟩ := hk.isBounded.subset_ball_lt 0 p
  let a := min (1/4:ℝ) (δ/(4*r))
  have ap : 0<a := lt_min (by norm_num) (div_pos dp (by positivity))
  have small : a≤1/4 := min_le_left ..
  have bound : a*r ≤ δ/4 := by
    have h : a≤δ/(4*r) := min_le_right ..
    have g := (le_div_iff₀ (show 0<4*r by positivity)).mp h
    linarith
  let d := fun x : P => if x∈K then a • (p-x) else 0
  have out {y : P} (hy : y∉V) : y∉K := fun h => hy (kv h)
  have mixed {x y : P} (hx : x∈K) (hy : y∉V) :
      dist (a • (p-x)) 0 ≤ (1/2:ℝ)*dist x y := by
    have gap : δ < dist x y := lt_of_not_ge fun g => hy (mem_cthickening_of_dist_le y x δ K hx ((dist_comm x y) ▸ g))
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ap,←dist_eq_norm,dist_comm p x]
    have sz : dist x p < r := size hx
    linarith [mul_le_mul_of_nonneg_left sz.le ap.le]
  have both {x y : P} (hx : x∈K) (hy : y∈K) : dist (d x) (d y) ≤ (1/2:ℝ)*dist x y := by
    simp only [d,hx,hy,ite_true,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
    rw [show p-x-(p-y)= -(x-y) by abel,norm_neg]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have lip : LipschitzOnWith (1/2:ℝ≥0) d (K ∪ Vᶜ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (d x) (d y) ≤ (1/2:ℝ)*dist x y
    rcases hx with h|h <;> rcases hy with g|g
    · exact both h g
    · simpa [d,h,out g] using mixed h g
    · simpa [d,g,out h,dist_comm x y,dist_comm (a • (p-y)) 0] using mixed g h
    · simp [d,out h,out g]
  obtain ⟨H,eq⟩ := extend_displacement _ d (by norm_num : (1/2:ℝ≥0)<1) lip
  refine ⟨H,V,1-a,hk.cthickening,subset,?_,by linarith,by linarith,?_⟩
  · intro t x hx
    rw [eq t x (Or.inr hx)]
    simp [d,out hx]
  · intro x hx
    rw [eq 1 x (Or.inl hx)]
    change x + (1:ℝ) • d x = _
    simp only [one_smul,d,hx,ite_true]
    module

/-- A planar chart that is already the germ of a global homeomorphism at p
extends on an entire compact convex subset of its coordinate domain. -/
theorem extend_convex_chart {K : Set P} (hk : IsCompact K) (convex : Convex ℝ K) {p : P} (hp : p∈K)
    (C : OpenPartialHomeomorph P P) (kin : K ⊆ C.source)
    (A : P ≃ₜ P) (germ : (A : P→P) =ᶠ[𝓝 p] C) :
    ∃ F : P ≃ₜ P, ∀ x∈K, F x = C x := by
  obtain ⟨H,V,s,vc,vs,supp,sp,sl,eq⟩ := shrink_step hk hp C.open_source kin
  let J := transplant C H V vc vs supp
  obtain ⟨r,rp,agree⟩ := Metric.mem_nhds_iff.mp germ
  have slice (x) (h : x∈K) : H.homeomorph 1 x ∈ K := by
    rw [eq x h]; exact convex hp h (by linarith) sp.le (by ring)
  have dist_step (x) (h : x∈K) : dist (H.homeomorph 1 x) p = s*dist x p := by
    rw [eq x h,dist_eq_norm,show (1-s) • p+s • x-p=s • (x-p) by module,norm_smul,Real.norm_eq_abs,abs_of_pos sp,dist_eq_norm]
  have claim (m : ℕ) : ∃ F : P ≃ₜ P, ∀ x∈K, s^m*dist x p < r → F x=C x := by
    induction m with
    | zero =>
      exact ⟨A,fun x _ h => agree (by simpa using h : x∈ball p r)⟩
    | succ m ih =>
      obtain ⟨F,ok⟩ := ih
      refine ⟨((H.homeomorph 1).trans F).trans (J.homeomorph 1).symm,fun x hx small => ?_⟩
      change (J.homeomorph 1).symm (F (H.homeomorph 1 x))=C x
      apply (J.homeomorph 1).injective
      rw [Homeomorph.apply_symm_apply,ok _ (slice x hx) (by rw [dist_step x hx,←mul_assoc,←pow_succ];exact small)]
      exact (transplant_on C H V vc vs supp 1 (kin hx)).symm
  obtain ⟨b,bp,size⟩ := hk.isBounded.subset_ball_lt 0 p
  obtain ⟨m,small⟩ := exists_pow_lt_of_lt_one (div_pos rp bp) sl
  obtain ⟨F,ok⟩ := claim m
  exact ⟨F,fun x hx => ok _ hx ((mul_le_mul_of_nonneg_left (size hx).le (pow_nonneg sp.le _)).trans_lt ((lt_div_iff₀ bp).mp small))⟩
/-- No orientation convention is needed for a global homeomorphism extending
a chart with one invertible strict derivative. -/
theorem extend_regular_convex_chart {K : Set P} (hk : IsCompact K) (convex : Convex ℝ K)
    {p : P} (hp : p∈K) (C : OpenPartialHomeomorph P P) (kin : K ⊆ C.source)
    (T : P ≃L[ℝ] P) (der : HasStrictFDerivAt (C : P→P) T.toContinuousLinearMap p) :
    ∃ F : P ≃ₜ P, ∀ x∈K, F x = C x := by
  let g := fun x : P => p + T.symm (C x - C p)
  have gd : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ P) p := by
    have h := ((T.symm.toContinuousLinearMap.hasStrictFDerivAt (x:=(fun x => C x - C p) p)).comp
      (f:=fun x => C x-C p) p (der.sub_const (C p))).const_add p
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext; intro x; exact T.symm_apply_apply x
  obtain ⟨H,eq,_⟩ := extend_small_germ g p (by simp [g]) gd (by simp) (univ_mem (f:=𝓝 p))
  let A := (((H.homeomorph 1).trans (Homeomorph.addRight (-p))).trans T.toHomeomorph).trans (Homeomorph.addLeft (C p))
  apply extend_convex_chart hk convex hp C kin A
  filter_upwards [eq] with x hx
  change C p + T (H.homeomorph 1 x + (-p)) = C x
  rw [hx]
  simp [g,add_comm,add_left_comm]
end
end KnotRemanence.MarkedPlane
