module

public import KnotRemanence.GaussLocality
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace KnotRemanence

variable {A G : Type*} [DecidableEq A] [AddCommGroup G]

/-- The signed deletion coefficient for one set of arrows. -/
def subdiagramCoefficient (f : Finset A → G) (s : Finset A) : G :=
  ∑ t ∈ s.powerset, ((-1 : ℤ) ^ (s.card-t.card)) • f t

theorem subdiagramCoefficient_empty (f : Finset A → G) :
    subdiagramCoefficient f ∅ = f ∅ := by
  simp [subdiagramCoefficient]

theorem subdiagramCoefficient_insert (f : Finset A → G) {a : A} {s : Finset A}
    (ha : a ∉ s) :
    subdiagramCoefficient f (insert a s) =
      subdiagramCoefficient (fun t => f (insert a t)) s - subdiagramCoefficient f s := by
  unfold subdiagramCoefficient
  rw [Finset.sum_powerset_insert ha,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hs := Finset.mem_powerset.mp ht
  have hna : a ∉ t := fun h => ha (hs h)
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hna]
  have he : s.card+1-t.card = (s.card-t.card)+1 := by omega
  rw [he,pow_succ,mul_neg_one,neg_zsmul]
  simp only [Nat.add_sub_add_right]
  abel

theorem subdiagramCoefficient_sub (f g : Finset A → G) (s : Finset A) :
    subdiagramCoefficient (fun t => f t-g t) s =
      subdiagramCoefficient f s - subdiagramCoefficient g s := by
  simp only [subdiagramCoefficient,zsmul_sub,Finset.sum_sub_distrib]

/-- GPV's subdiagram transform followed by signed deletion inversion. -/
theorem subdiagram_inversion (f : Finset A → G) (s : Finset A) :
    (∑ t ∈ s.powerset, subdiagramCoefficient f t) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [subdiagramCoefficient_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h : ∀ t ∈ s.powerset, subdiagramCoefficient f (insert a t) =
        subdiagramCoefficient (fun u => f (insert a u)) t - subdiagramCoefficient f t :=
      fun t ht => subdiagramCoefficient_insert f (fun h => ha (Finset.mem_powerset.mp ht h))
    rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,ih,ih]
    abel

theorem subdiagram_zeta_insert (f : Finset A → G) {a : A} {s : Finset A} (ha : a ∉ s) :
    (∑ t ∈ (insert a s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + (∑ t ∈ s.powerset, f (insert a t)) :=
  Finset.sum_powerset_insert ha f

/-- The inverse order also holds, so the signed coefficients are unique. -/
theorem subdiagram_inversion_reverse (f : Finset A → G) (s : Finset A) :
    subdiagramCoefficient (fun u => ∑ t ∈ u.powerset, f t) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [subdiagramCoefficient_empty]
  | @insert a s ha ih =>
    rw [subdiagramCoefficient_insert _ ha,← subdiagramCoefficient_sub]
    calc
      _ = subdiagramCoefficient (fun u => ∑ t ∈ u.powerset, f (insert a t)) s := by
        apply Finset.sum_congr rfl
        intro u hu
        have hna : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
        dsimp only
        rw [Finset.sum_powerset_insert hna]
        abel_nf
      _ = _ := ih _

theorem subdiagramCoefficient_eq_zero_of_unused (f : Finset A → G)
    {a : A} {s : Finset A} (ha : a ∈ s)
    (h : ∀ t ⊆ s.erase a, f (insert a t) = f t) :
    subdiagramCoefficient f s = 0 := by
  rw [← Finset.insert_erase ha,subdiagramCoefficient_insert _ (Finset.notMem_erase _ _)]
  have he : subdiagramCoefficient (fun t => f (insert a t)) (s.erase a) =
      subdiagramCoefficient f (s.erase a) := by
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only
    rw [h t (Finset.mem_powerset.mp ht)]
  rw [he,sub_self]

theorem subdiagramCoefficient_const (g : G) {s : Finset A} (hn : s.Nonempty) :
    subdiagramCoefficient (fun _ => g) s = 0 := by
  obtain ⟨a,ha⟩ := hn
  exact subdiagramCoefficient_eq_zero_of_unused _ ha (fun _ _ => rfl)

theorem subdiagramCoefficient_congr (f g : Finset A → G) (s : Finset A)
    (he : ∀ t ⊆ s, f t = g t) : subdiagramCoefficient f s = subdiagramCoefficient g s := by
  apply Finset.sum_congr rfl
  intro t ht
  rw [he t (Finset.mem_powerset.mp ht)]

theorem subdiagram_inversion_truncated (f : Finset A → G) (s : Finset A) (d : ℕ)
    (hz : ∀ t ⊆ s, d < t.card → subdiagramCoefficient f t = 0) :
    (∑ t ∈ s.powerset.filter (fun t => t.card ≤ d), subdiagramCoefficient f t) = f s := by
  rw [← subdiagram_inversion f s]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t ht hn
  exact hz t (Finset.mem_powerset.mp ht) (by simpa [ht] using hn)

/-- The inversion is independent of injective labels. This handles the
actual reindexing of all subdiagrams, including their cardinality signs. -/
theorem subdiagramCoefficient_image {B : Type*} [DecidableEq B]
    (e : A → B) (he : Function.Injective e) (f : Finset A → G) (g : Finset B → G)
    (s : Finset A) (h : ∀ t ⊆ s, g (t.image e) = f t) :
    subdiagramCoefficient g (s.image e) = subdiagramCoefficient f s := by
  unfold subdiagramCoefficient
  rw [Finset.powerset_image,Finset.sum_image (Finset.image_injOn_powerset_of_injOn he.injOn)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_image_of_injective s he,Finset.card_image_of_injective t he,
    h t (Finset.mem_powerset.mp ht)]

end KnotRemanence
