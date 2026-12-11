import TrexagonCompat
import RegularActualGraphSide

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

structure GraphCollar (p : C(Time,ℂ)) where
  radius : ℝ
  positive : 0 < radius
  cutoff : C(Time,ℝ)
  bounds : ∀ z, cutoff z ∈ Icc (0:ℝ) 1
  ends : cutoff 0=1 ∧ cutoff 1=1
  clear : ∀ z, cutoff z ≠ 0 → radius < |(p z).re|

def graphCollarOfEndpoints (p : C(Time,ℂ))
    (ends : (p 0).re ≠ 0 ∧ (p 1).re ≠ 0) : GraphCollar p := by
  let r := min |(p 0).re| |(p 1).re| / 4
  have rp : 0 < r := div_pos (lt_min (abs_pos.mpr ends.1) (abs_pos.mpr ends.2)) (by norm_num)
  let w : C(Time,ℝ) := ⟨fun z => min 1 (max 0 (|(p z).re|/r-1)),by fun_prop⟩
  have bound (z) : w z ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  have endpoint (z : Time) (large : 2*r ≤ |(p z).re|) : w z=1 := by
    change min 1 (max 0 (|(p z).re|/r-1)) = 1
    apply min_eq_left
    change 1 ≤ max 0 (|(p z).re|/r-1)
    apply (le_max_right _ _).trans'
    have h : (2:ℝ) ≤ |(p z).re|/r := (le_div_iff₀ rp).mpr (by linarith)
    linarith
  refine ⟨r,rp,w,bound,⟨endpoint 0 ?_,endpoint 1 ?_⟩,?_⟩
  · dsimp [r]
    linarith [min_le_left |(p 0).re| |(p 1).re|,abs_nonneg ((p 0).re)]
  · dsimp [r]
    linarith [min_le_right |(p 0).re| |(p 1).re|,abs_nonneg ((p 1).re)]
  · intro z active
    by_contra h
    have q : |(p z).re|/r ≤ 1 := (div_le_one rp).mpr (le_of_not_gt h)
    apply active
    change min 1 (max 0 (|(p z).re|/r-1))=0
    rw [max_eq_left (by linarith)]
    norm_num

namespace GraphCollar
variable {p : C(Time,ℂ)}

def normalize (C : GraphCollar p) (q : C(Time,ℂ)) : C(Time,ℂ) :=
  ⟨fun z => (1-C.cutoff z) • q z,by fun_prop⟩

theorem normalized_ends (C : GraphCollar p) (q : C(Time,ℂ)) :
    C.normalize q 0=0 ∧ C.normalize q 1=0 := by
  simp [normalize,C.ends.1,C.ends.2]

theorem norm_normalized_le (C : GraphCollar p) (q : C(Time,ℂ)) (z : Time) :
    ‖C.normalize q z‖ ≤ ‖q z‖ := by
  change ‖(1-C.cutoff z) • q z‖ ≤ ‖q z‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (C.bounds z).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(C.bounds z).1])

private theorem scaled_real_gap (C : GraphCollar p) (q : C(Time,ℂ))
    (small : ∀ z, ‖q z‖ < C.radius) (z : Time) (active : C.cutoff z ≠ 0)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : (a • q z-p z).re ≠ 0 := by
  intro zero
  have eq : a*(q z).re=(p z).re := by
    simpa only [Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_eq_zero] using! zero
  have bound : |a*(q z).re| ≤ ‖q z‖ := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) ha.1).trans
      (mul_le_of_le_one_left (norm_nonneg _) ha.2)
  rw [eq] at bound
  linarith [C.clear z active,small z]

theorem normalized_side (C : GraphCollar p) (q : C(Time,ℂ)) {k : ℝ}
    (small : ∀ z, ‖q z‖ < C.radius)
    (side : ∀ z, (q z-p z).re=0 → 0 < k*(q z-p z).im) :
    ∀ z, (C.normalize q z-p z).re=0 → 0 < k*(C.normalize q z-p z).im := by
  intro z zero
  by_cases inactive : C.cutoff z=0
  · simpa [normalize,inactive] using! side z (by simpa [normalize,inactive] using! zero)
  · exact False.elim (C.scaled_real_gap q small z inactive
      ⟨sub_nonneg.mpr (C.bounds z).2,by linarith [(C.bounds z).1]⟩ zero)

theorem normalization_motion (C : GraphCollar p) (q : C(Time,ℂ))
    (sourceInside : ∀ z, ‖p z‖ < 1) (returnInside : ∀ z, ‖q z‖ < 1)
    (small : ∀ z, ‖q z‖ < C.radius) (apart : ∀ z, q z ≠ p z) :
    ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
      (∀ v, (H v).1=v.1) ∧
      (∀ z w, H ((0,z),w)=((0,z),w)) ∧
      (∀ z, H ((1,z),p z)=((1,z),p z) ∧
        H ((1,z),q z)=((1,z),C.normalize q z)) ∧
      (∀ v w, 1 ≤ ‖w‖ → H (v,w)=(v,w)) ∧
      (∀ z, C.cutoff z=0 → ∀ t w, H ((t,z),w)=((t,z),w)) := by
  let fixed : C(Time × Time,ℂ) := ⟨fun v => p v.2,p.continuous.comp continuous_snd⟩
  let moving : C(Time × Time,ℂ) :=
    ⟨fun v => (1-v.1.val*C.cutoff v.2) • q v.2,by fun_prop⟩
  have coefficient (t z : Time) : 1-t.val*C.cutoff z ∈ Icc (0:ℝ) 1 := by
    constructor
    · nlinarith [t.property.1,t.property.2,(C.bounds z).1,(C.bounds z).2]
    · nlinarith [t.property.1,(C.bounds z).1]
  have bounded (v : Time × Time) : ‖fixed v‖ < 1 ∧ ‖moving v‖ < 1 := by
    refine ⟨sourceInside v.2,?_⟩
    change ‖(1-v.1.val*C.cutoff v.2) • q v.2‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (coefficient v.1 v.2).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coefficient v.1 v.2).2).trans_lt (returnInside v.2)
  have disjoint (v : Time × Time) : fixed v ≠ moving v := by
    by_cases inactive : C.cutoff v.2=0
    · simpa [fixed,moving,inactive] using! (apart v.2).symm
    · intro eq
      exact C.scaled_real_gap q small v.2 inactive (coefficient v.1 v.2)
        (by have h := congrArg Complex.re eq.symm; simpa [fixed,moving] using! sub_eq_zero.mpr h)
  obtain ⟨H,level,start,moves,rim,unchanged⟩ := Tangle.extend_two_strands fixed moving bounded disjoint
  refine ⟨H,level,start,?_,rim,?_⟩
  · intro z
    simpa [fixed,moving,normalize] using! moves 1 z
  · intro z inactive
    apply unchanged
    intro t
    simp [fixed,moving,inactive]

theorem normalized_relative (C : GraphCollar p) (q Q : C(Time,ℂ))
    {k : ℝ} (kn : k ≠ 0)
    (sourceInside : ∀ z, ‖p z‖ < 1)
    (qInside : ∀ z, ‖q z‖ < 1) (QInside : ∀ z, ‖Q z‖ < 1)
    (qSmall : ∀ z, ‖q z‖ < C.radius) (QSmall : ∀ z, ‖Q z‖ < C.radius)
    (qSide : ∀ z, (q z-p z).re=0 → 0 < k*(q z-p z).im)
    (QSide : ∀ z, (Q z-p z).re=0 → 0 < k*(Q z-p z).im) :
    Tangle.Relative p (C.normalize q) p (C.normalize Q) {0,1} := by
  apply Tangle.same_slit_plane_relative p (C.normalize q) p (C.normalize Q) {0,1}
    (⟨0,-k⟩ : ℂ) (by intro h; exact kn (by simpa using! congrArg Complex.im h))
  · intro z
    exact max_lt (max_lt (sourceInside z) ((C.norm_normalized_le q z).trans_lt (qInside z)))
      (max_lt (sourceInside z) ((C.norm_normalized_le Q z).trans_lt (QInside z)))
  · intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨rfl,(C.normalized_ends q).1.trans (C.normalized_ends Q).1.symm⟩
    · exact ⟨rfl,(C.normalized_ends q).2.trans (C.normalized_ends Q).2.symm⟩
  · intro z
    exact rotated_normal_mem_slitPlane kn _ (C.normalized_side q qSmall qSide z)
  · intro z
    exact rotated_normal_mem_slitPlane kn _ (C.normalized_side Q QSmall QSide z)

end GraphCollar
end
end Trefoil.Cone
