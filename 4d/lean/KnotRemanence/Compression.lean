module

public import KnotRemanence.Cancellation
public import KnotRemanence.Counting
public import Mathlib.Logic.Relation

@[expose] public section

namespace KnotRemanence

variable {P G : Type*} [AddCommGroup G]

structure LocalTerm (r k : ℕ) (G : Type*) [AddCommGroup G] where
  eval : Cube r → G
  support : Finset (Fin r)
  card_le : support.card ≤ k
  depends : DependsOn eval support

/-- Interface still requiring a proof from actual inscribed-knot geometry and GPV.
The fields specify actual deletion states, smaller sizes, and the local expansion.
They are hypotheses of the theorems below, not added axioms. -/
structure DeletionCrossing (size : P → ℕ) (v : P → G) (n d : ℕ) (p q : P) where
  leftLength : ℕ
  rightLength : ℕ
  size_count : leftLength + rightLength + 4 = n
  r : ℕ
  r_eq : r = (leftLength + 1) / 2 + (rightLength + 1) / 2
  plus : Cube r → P
  minus : Cube r → P
  plus_origin : plus (zeroCube r) = p
  minus_origin : minus (zeroCube r) = q
  smaller : ∀ x, x ≠ zeroCube r → size (plus x) < n ∧ size (minus x) < n
  terms : List (LocalTerm r (2 * d - 2) G)
  expansion : ∀ x, v (plus x) - v (minus x) = (terms.map (fun t => t.eval x)).sum

theorem crossing_preserves_value {size : P → ℕ} {v : P → G} {n d : ℕ} {p q : P}
    (hd : 1 ≤ d) (hn : 4 * d < n) (c : DeletionCrossing size v n d p q)
    (hsmall : ∀ z, size z < n → v z = 0) : v p = v q := by
  have hr : 2 * d - 2 < c.r := by
    apply cancellation_threshold d c.r hd
    rw [c.r_eq]
    exact two_path_count c.leftLength c.rightLength n d hd c.size_count (by omega)
  let fs : List (Cube c.r → G) := c.terms.map (fun t => t.eval)
  have hfs : ∀ f ∈ fs, ∃ s : Finset (Fin c.r), s.card < c.r ∧ DependsOn f s := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨t.support, lt_of_le_of_lt t.card_le hr, t.depends⟩
  have hc : altSum c.r (fun x => v (c.plus x) - v (c.minus x)) = 0 := by
    have heq : (fun x => v (c.plus x) - v (c.minus x)) =
        (fun x => (fs.map (fun f => f x)).sum) := by
      funext x
      simpa [fs, List.map_map, Function.comp_def] using c.expansion x
    rw [heq]
    exact altSum_eq_zero_of_local_terms fs hfs
  have hzero := origin_eq_zero_of_cancellation _ hc (by
    intro x hx
    obtain ⟨hp, hm⟩ := c.smaller x hx
    rw [hsmall _ hp, hsmall _ hm, sub_self])
  rw [c.plus_origin, c.minus_origin] at hzero
  exact sub_eq_zero.mp hzero

/-- A generic path consists of isotopy intervals and isolated deletion crossings. -/
inductive Step (size : P → ℕ) (v : P → G) (n d : ℕ) : P → P → Prop
  | unchanged {p q} (h : v p = v q) : Step size v n d p q
  | crossing {p q} (c : DeletionCrossing size v n d p q) : Step size v n d p q

theorem chain_preserves_value {size : P → ℕ} {v : P → G} {n d : ℕ} {p q : P}
    (hd : 1 ≤ d) (hn : 4 * d < n)
    (hsmall : ∀ z, size z < n → v z = 0)
    (path : Relation.ReflTransGen (Step size v n d) p q) : v p = v q := by
  induction path with
  | refl => rfl
  | tail path step ih =>
    apply ih.trans
    cases step with
    | unchanged h => exact h
    | crossing c => exact crossing_preserves_value hd hn c hsmall

/-- The missing geometric input, including the knot-theoretic locality expansion.
For each large witness, supply a generic chain to a zero-valued endpoint.
For normalized invariants the intended endpoint is an inscribed unknot. -/
def HasDeletionPaths (size : P → ℕ) (v : P → G) (d : ℕ) : Prop :=
  ∀ p, 4 * d < size p → ∃ q, v q = 0 ∧
    Relation.ReflTransGen (Step size v (size p) d) p q

/-- Conditional 4d compression: fully checked from the explicit deletion-path input.
This does NOT assert that HasDeletionPaths holds for analytic knots. -/
theorem compression_of_deletion_paths (size : P → ℕ) (v : P → G) (d : ℕ)
    (hd : 1 ≤ d) (geometry : HasDeletionPaths size v d)
    (p : P) (hp : v p ≠ 0) : ∃ q, size q ≤ 4 * d ∧ v q ≠ 0 := by
  classical
  have h : ∃ n, ∃ q, size q = n ∧ v q ≠ 0 := ⟨size p, p, rfl, hp⟩
  let n := Nat.find h
  obtain ⟨q, hsize, hq⟩ := Nat.find_spec h
  have hsmall : ∀ z, size z < n → v z = 0 := by
    intro z hz
    by_contra hne
    exact Nat.find_min h hz ⟨z, rfl, hne⟩
  by_cases hn : n ≤ 4 * d
  · exact ⟨q, hsize.trans_le hn, hq⟩
  · have hlarge : 4 * d < size q := by omega
    obtain ⟨u, hu, path⟩ := geometry q hlarge
    have hzero : v q = 0 := (chain_preserves_value hd hlarge (by
      intro z hz
      exact hsmall z (by omega)) path).trans hu
    exact False.elim (hq hzero)

/-- The source follows once one supplies an inscribed polygon of the same value. -/
theorem source_compression_of_deletion_paths (size : P → ℕ) (v : P → G) (d : ℕ)
    (hd : 1 ≤ d) (geometry : HasDeletionPaths size v d)
    (sourceValue : G) (hs : sourceValue ≠ 0)
    (approximation : ∃ p, v p = sourceValue) :
    ∃ q, size q ≤ 4 * d ∧ v q ≠ 0 := by
  obtain ⟨p, hp⟩ := approximation
  apply compression_of_deletion_paths size v d hd geometry p
  simpa [hp] using hs

/-- A triangle handles a nonzero constant (unknot) value. -/
theorem compression_with_unknot_case (size : P → ℕ) (v : P → G) (d : ℕ)
    (hd : 1 ≤ d) (unknotValue : G)
    (triangle : ∃ t, size t ≤ 3 ∧ v t = unknotValue)
    (geometry : unknotValue = 0 → HasDeletionPaths size v d)
    (p : P) (hp : v p ≠ 0) : ∃ q, size q ≤ 4 * d ∧ v q ≠ 0 := by
  by_cases hu : unknotValue = 0
  · exact compression_of_deletion_paths size v d hd (geometry hu) p hp
  · obtain ⟨t, ht, hv⟩ := triangle
    exact ⟨t, by omega, by simpa [hv] using hu⟩

end KnotRemanence
