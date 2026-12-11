import TrexagonCompat
import Trefoil.Clearance

namespace Trefoil.AlignedCut
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def balls (ε : ℝ) (S : Set E) : Set E :=
  {y | ∃ x ∈ S, dist y x ≤ ε}

def sweep (o : E) (S : Set E) : Set E :=
  {y | ∃ r ∈ Icc (0 : ℝ) 1, ∃ x ∈ S, y = (1-r) • o + r • x}

omit [NormedSpace ℝ E] in
private theorem balls_sub {ε : ℝ} {S : Set E} :
    balls ε S ⊆ cthickening ε S := by
  rintro y ⟨x,hx,h⟩
  exact mem_cthickening_of_dist_le y x ε S hx h

theorem sweep_perturbed {o : E} {S U : Set E} {ε : ℝ}
    (ho : ‖o‖ ≤ ε) (hU : U ⊆ balls ε S) :
    sweep o U ⊆ cthickening ε (radial S) := by
  rintro _ ⟨r,hr,x,hx,rfl⟩
  obtain ⟨z,hz,hd⟩ := hU hx
  apply mem_cthickening_of_dist_le _ (r • z) ε (radial S) ⟨(r,z), ⟨hr,hz⟩, rfl⟩
  rw [dist_eq_norm] at hd
  rw [dist_eq_norm, add_sub_assoc, ←smul_sub]
  calc
    _ ≤ ‖(1-r) • o‖ + ‖r • (x-z)‖ := norm_add_le _ _
    _ = (1-r)*‖o‖ + r*‖x-z‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
    _ ≤ (1-r)*ε + r*ε := add_le_add
      (mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left hd hr.1)
    _ = ε := by ring

theorem simultaneous_spectator_clearance
    {f : ℝ → E} (hf : Continuous f) {d : E} (height : E →ₗ[ℝ] ℝ)
    (hd : 0 < height d) (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d)
    (order : Aligned f d) {cut p : ℝ}
    (hc : cut ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (hit : f cut = p • d)
    (early late : Finset ℝ)
    (he : ∀ x ∈ early, x ∈ Ico 0 p) (hl : ∀ x ∈ late, x ∈ Ioc p 1) :
    ∃ ε > 0, ∀ (o : E) (S T : Set E), ‖o‖ ≤ ε →
      S ⊆ balls ε (leftLoop f d cut p) → T ⊆ balls ε (rightLoop f d cut p) →
      let B := balls ε ((fun x : ℝ => x • d) '' (early : Set ℝ))
      let C := balls ε ((fun x : ℝ => x • d) '' (late : Set ℝ))
      Disjoint (sweep o B) (T ∪ C) ∧ Disjoint (sweep o S) C := by
  classical
  let A := (fun x : ℝ => x • d) '' (early : Set ℝ)
  let Z := (fun x : ℝ => x • d) '' (late : Set ℝ)
  have hA : IsCompact A := (early.finite_toSet.image _).isCompact
  have hZ : IsClosed Z := (late.finite_toSet.image _).isClosed
  have ne : d ≠ 0 := by rintro rfl; simp at hd
  have left : Disjoint (radial A) (rightLoop f d cut p) := by
    rw [Set.disjoint_left]
    rintro y ⟨⟨r,w⟩, ⟨hr,hw⟩, rfl⟩ hy
    obtain ⟨x,hx,rfl⟩ := hw
    have ex := he x hx
    have axis : r • (x • d) ∈ axisPart d 0 x := by
      refine ⟨r*x,⟨mul_nonneg hr.1 ex.1, ?_⟩, mul_smul ..⟩
      simpa using! mul_le_mul_of_nonneg_right hr.2 ex.1
    exact Set.disjoint_left.mp (earlier_misses_stationary ne order hc hp hit ex.2) axis hy
  have right : Disjoint (radial (leftLoop f d cut p)) Z := by
    rw [Set.disjoint_left]
    rintro y hy ⟨x,hx,rfl⟩
    exact later_misses_cone height hd support order hc hp hit (hl x hx).1 hy
  have subset : Z ⊆ rightLoop f d cut p := by
    rintro _ ⟨x,hx,rfl⟩
    exact Or.inr ⟨x,⟨(hl x hx).1.le,(hl x hx).2⟩,rfl⟩
  obtain ⟨a,ha,ha'⟩ := left.exists_cthickenings (radial_compact hA)
    (rightLoop_compact hf ..).isClosed
  obtain ⟨b,hb,hb'⟩ := right.exists_cthickenings
    (radial_compact (leftLoop_compact hf ..)) hZ
  let ε := min a b
  refine ⟨ε, lt_min ha hb, ?_⟩
  intro o S T ho hs ht
  change Disjoint (sweep o (balls ε A)) (T ∪ balls ε Z) ∧ Disjoint (sweep o S) (balls ε Z)
  have lateBall : balls ε Z ⊆ balls ε (rightLoop f d cut p) := by
    rintro _ ⟨z,hz,h⟩
    exact ⟨z,subset hz,h⟩
  constructor
  · exact ha'.mono ((sweep_perturbed ho (Subset.rfl : balls ε A ⊆ _)).trans
      (cthickening_mono (min_le_left ..) _))
      (((union_subset ht lateBall).trans balls_sub).trans (cthickening_mono (min_le_left ..) _))
  · exact hb'.mono ((sweep_perturbed ho hs).trans (cthickening_mono (min_le_right ..) _))
      (balls_sub.trans (cthickening_mono (min_le_right ..) _))

end Trefoil.AlignedCut
