module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push

/-! Alternating cancellation on a Boolean deletion cube, over any abelian group. -/

@[expose] public section

namespace KnotRemanence

abbrev Cube (r : ℕ) := Fin r → Bool

def zeroCube (r : ℕ) : Cube r := fun _ => false

def cubeCons {r : ℕ} (b : Bool) (x : Cube r) : Cube (r + 1) := Fin.cases b x

def altSum {G : Type*} [AddCommGroup G] : (r : ℕ) → (Cube r → G) → G
  | 0, f => f (zeroCube 0)
  | r + 1, f => altSum r (fun x => f (cubeCons false x)) -
      altSum r (fun x => f (cubeCons true x))

variable {G : Type*} [AddCommGroup G]

theorem cubeCons_false_zero (r : ℕ) : cubeCons false (zeroCube r) = zeroCube (r+1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem altSum_zero (r : ℕ) : altSum r (fun _ => (0 : G)) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [altSum, ih]

theorem altSum_add (r : ℕ) (f g : Cube r → G) :
    altSum r (fun x => f x + g x) = altSum r f + altSum r g := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [altSum, ih]; abel

theorem altSum_sub (r : ℕ) (f g : Cube r → G) :
    altSum r (fun x => f x - g x) = altSum r f - altSum r g := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [altSum, ih]; abel

/-- The value of f is determined by the listed deletion choices. -/
def DependsOn {r : ℕ} (f : Cube r → G) (s : Finset (Fin r)) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

/-- An unused deletion choice forces the entire alternating sum to vanish. -/
theorem altSum_eq_zero_of_unused (r : ℕ) (f : Cube r → G) (j : Fin r)
    (h : ∀ x y, (∀ i, i ≠ j → x i = y i) → f x = f y) :
    altSum r f = 0 := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    revert h
    refine Fin.cases ?_ (fun k => ?_) j
    · intro h
      have heq : (fun x => f (cubeCons false x)) = (fun x => f (cubeCons true x)) := by
        funext x
        apply h
        intro i hi
        cases i using Fin.cases with
        | zero => exact False.elim (hi rfl)
        | succ k => rfl
      simp only [altSum, heq, sub_self]
    · intro h
      have hbranch (b : Bool) : altSum r (fun x => f (cubeCons b x)) = 0 := by
        apply ih _ k
        intro x y hxy
        apply h
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ l =>
          apply hxy
          intro hl
          apply hi
          exact congrArg Fin.succ hl
      simp only [altSum, hbranch, sub_self]

theorem altSum_eq_zero_of_support {r : ℕ} (f : Cube r → G)
    (s : Finset (Fin r)) (hdep : DependsOn f s) (hcard : s.card < r) :
    altSum r f = 0 := by
  classical
  have hex : ∃ j : Fin r, j ∉ s := by
    by_contra! h
    have hs : s = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    simp [hs] at hcard
  obtain ⟨j, hj⟩ := hex
  apply altSum_eq_zero_of_unused r f j
  intro x y hxy
  apply hdep
  intro i hi
  apply hxy
  intro hij
  exact hj (hij ▸ hi)

theorem altSum_list_sum (r : ℕ) (fs : List (Cube r → G)) :
    altSum r (fun x => (fs.map (fun f => f x)).sum) =
      (fs.map (altSum r)).sum := by
  induction fs with
  | nil => simp [altSum_zero]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [altSum_add, ih]

/-- A finite sum of terms with proper supports has zero alternating sum. -/
theorem altSum_eq_zero_of_local_terms {r : ℕ}
    (fs : List (Cube r → G))
    (h : ∀ f ∈ fs, ∃ s : Finset (Fin r), s.card < r ∧ DependsOn f s) :
    altSum r (fun x => (fs.map (fun f => f x)).sum) = 0 := by
  rw [altSum_list_sum]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
  obtain ⟨s, hs, hd⟩ := h f hf
  exact altSum_eq_zero_of_support f s hd hs

/-- If all nonempty deletions vanish, the alternating sum is its undeleted value. -/
theorem altSum_eq_origin (r : ℕ) (f : Cube r → G)
    (h : ∀ x, x ≠ zeroCube r → f x = 0) :
    altSum r f = f (zeroCube r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hf : altSum r (fun x => f (cubeCons false x)) = f (zeroCube (r+1)) := by
      rw [ih]
      · rw [cubeCons_false_zero]
      · intro x hx
        apply h
        intro heq
        apply hx
        funext i
        exact congrFun heq i.succ
    have ht : (fun x => f (cubeCons true x)) = (fun _ => 0) := by
      funext x
      apply h
      intro heq
      have bad := congrFun heq 0
      simp [cubeCons, zeroCube] at bad
    simp only [altSum, hf, ht, altSum_zero, sub_zero]

/-- This is the algebraic step used at a minimal-witness crossing. -/
theorem origin_eq_zero_of_cancellation {r : ℕ} (f : Cube r → G)
    (hc : altSum r f = 0)
    (h : ∀ x, x ≠ zeroCube r → f x = 0) : f (zeroCube r) = 0 := by
  rw [altSum_eq_origin r f h] at hc
  exact hc

end KnotRemanence
