module

public import KnotRemanence.Reconstruction
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
The universal normalized group for any specified crossing-resolution system.
The system is a parameter; constructing it from geometric singular knots is separate.
Unlike the first version, the universal group and its factorization are constructed here.
-/

@[expose] public section

namespace KnotRemanence

universe w

variable {K S G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem map_altSum (r : ℕ) (f : Cube r → G) (φ : G →+ H) :
    φ (altSum r f) = altSum r (fun x => φ (f x)) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [altSum, map_sub, ih]

/-- S indexes the singular objects, each with d+1 independently resolved crossings. -/
structure ResolutionSystem (K S : Type*) (d : ℕ) where
  unknot : K
  resolve : S → Cube (d+1) → K

def HasOrder {d : ℕ} (R : ResolutionSystem K S d) (v : K → G) : Prop :=
  ∀ s, altSum (d+1) (fun x => v (R.resolve s x)) = 0

def IsNormalized {d : ℕ} (R : ResolutionSystem K S d) (v : K → G) : Prop :=
  v R.unknot = 0

def normalizeValue {d : ℕ} (R : ResolutionSystem K S d) (v : K → G) (k : K) : G :=
  v k - v R.unknot

theorem altSum_constant_succ (r : ℕ) (g : G) : altSum (r+1) (fun _ => g) = 0 := by
  simp only [altSum, sub_self]

theorem normalizeValue_hasOrder {d : ℕ} (R : ResolutionSystem K S d) (v : K → G)
    (ho : HasOrder R v) : HasOrder R (normalizeValue R v) := by
  intro s
  change altSum (d+1) (fun x => v (R.resolve s x) - v R.unknot) = 0
  rw [altSum_sub, ho s, altSum_constant_succ, sub_self]

theorem normalizeValue_normalized {d : ℕ} (R : ResolutionSystem K S d) (v : K → G) :
    IsNormalized R (normalizeValue R v) := by
  exact sub_self _

noncomputable def resolutionRelation {d : ℕ} (R : ResolutionSystem K S d)
    (s : S) : FreeAbelianGroup K :=
  altSum (d+1) (fun x => FreeAbelianGroup.of (R.resolve s x))

noncomputable def relationSubgroup {d : ℕ} (R : ResolutionSystem K S d) :
    AddSubgroup (FreeAbelianGroup K) :=
  AddSubgroup.closure (Set.range (resolutionRelation R) ∪ {FreeAbelianGroup.of R.unknot})

abbrev UniversalGroup {d : ℕ} (R : ResolutionSystem K S d) :=
  FreeAbelianGroup K ⧸ relationSubgroup R

noncomputable def universalValue {d : ℕ} (R : ResolutionSystem K S d) (k : K) :
    UniversalGroup R :=
  QuotientAddGroup.mk' (relationSubgroup R) (FreeAbelianGroup.of k)

theorem universalValue_normalized {d : ℕ} (R : ResolutionSystem K S d) :
    IsNormalized R (universalValue R) := by
  apply (QuotientAddGroup.eq_zero_iff (FreeAbelianGroup.of R.unknot)).mpr
  exact AddSubgroup.subset_closure (Or.inr rfl)

theorem universalValue_hasOrder {d : ℕ} (R : ResolutionSystem K S d) :
    HasOrder R (universalValue R) := by
  intro s
  change altSum (d+1) (fun x => QuotientAddGroup.mk' (relationSubgroup R)
    (FreeAbelianGroup.of (R.resolve s x))) = 0
  rw [← map_altSum]
  apply (QuotientAddGroup.eq_zero_iff (resolutionRelation R s)).mpr
  exact AddSubgroup.subset_closure (Or.inl ⟨s, rfl⟩)

theorem relations_in_kernel {d : ℕ} (R : ResolutionSystem K S d) (v : K → G)
    (ho : HasOrder R v) (hn : IsNormalized R v) :
    relationSubgroup R ≤ (FreeAbelianGroup.lift v).ker := by
  apply (AddSubgroup.closure_le (K := (FreeAbelianGroup.lift v).ker)).mpr
  intro a ha
  rcases ha with ⟨s, rfl⟩ | ha
  · change FreeAbelianGroup.lift v (resolutionRelation R s) = 0
    simpa [resolutionRelation, map_altSum] using ho s
  · have ha' : a = FreeAbelianGroup.of R.unknot := ha
    subst a
    change FreeAbelianGroup.lift v (FreeAbelianGroup.of R.unknot) = 0
    simpa [IsNormalized] using hn

noncomputable def factorInvariant {d : ℕ} (R : ResolutionSystem K S d) (v : K → G)
    (ho : HasOrder R v) (hn : IsNormalized R v) : UniversalGroup R →+ G :=
  QuotientAddGroup.lift (relationSubgroup R) (FreeAbelianGroup.lift v)
    (relations_in_kernel R v ho hn)

@[simp] theorem factorInvariant_apply {d : ℕ} (R : ResolutionSystem K S d) (v : K → G)
    (ho : HasOrder R v) (hn : IsNormalized R v) (k : K) :
    factorInvariant R v ho hn (universalValue R k) = v k := by
  simp [factorInvariant, universalValue]

theorem factorInvariant_unique {d : ℕ} (R : ResolutionSystem K S d) (v : K → G)
    (ho : HasOrder R v) (hn : IsNormalized R v)
    (φ : UniversalGroup R →+ G) (hφ : ∀ k, φ (universalValue R k) = v k) :
    φ = factorInvariant R v ho hn := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro k
  simpa [universalValue] using (hφ k).trans (factorInvariant_apply R v ho hn k).symm

theorem factor_hasOrder {d : ℕ} (R : ResolutionSystem K S d)
    (φ : UniversalGroup R →+ G) : HasOrder R (fun k => φ (universalValue R k)) := by
  intro s
  rw [← map_altSum, universalValue_hasOrder R s, map_zero]

theorem factor_normalized {d : ℕ} (R : ResolutionSystem K S d)
    (φ : UniversalGroup R →+ G) : IsNormalized R (fun k => φ (universalValue R k)) := by
  change φ (universalValue R R.unknot) = 0
  rw [universalValue_normalized R, map_zero]

/-- Exact characterization of normalized maps satisfying all the resolution relations. -/
theorem finite_type_iff_factorization {d : ℕ} (R : ResolutionSystem K S d) (v : K → G) :
    (HasOrder R v ∧ IsNormalized R v) ↔
      ∃! φ : UniversalGroup R →+ G, ∀ k, φ (universalValue R k) = v k := by
  constructor
  · rintro ⟨ho, hn⟩
    exact ⟨factorInvariant R v ho hn, factorInvariant_apply R v ho hn,
      fun φ hφ => factorInvariant_unique R v ho hn φ hφ⟩
  · rintro ⟨φ, hφ, _⟩
    have hv : v = fun k => φ (universalValue R k) := (funext hφ).symm
    rw [hv]
    exact ⟨factor_hasOrder R φ, factor_normalized R φ⟩

/-- A common finite list reconstructs all normalized finite-type maps, in all groups.
The knot-geometric deletion paths are still required for the universal values. -/
theorem resolution_system_reconstruction {P : Type*} {d : ℕ}
    (R : ResolutionSystem K S d) (size : P → ℕ) (knotType : P → K)
    (hd : 1 ≤ d)
    (geometry : HasDeletionPaths size (fun p => universalValue R (knotType p)) d)
    (p : P) :
    ∃ terms : List (ℤ × P), SmallTerms size d terms ∧
      ∀ (C : Type w) [AddCommGroup C] (v : K → C),
        HasOrder R v → IsNormalized R v →
        combinationValue (fun q => v (knotType q)) terms = v (knotType p) := by
  obtain ⟨terms, hs, hv⟩ := universal_reconstruction size
    (fun q => universalValue R (knotType q)) d hd geometry p
  refine ⟨terms, hs, ?_⟩
  intro C inst v ho hn
  simpa using hv C (factorInvariant R v ho hn)

/-- The manuscript's normalized-value identity, without requiring v(U)=0. -/
theorem reconstruction_for_all_order_maps {P : Type*} {d : ℕ}
    (R : ResolutionSystem K S d) (size : P → ℕ) (knotType : P → K)
    (hd : 1 ≤ d)
    (geometry : HasDeletionPaths size (fun p => universalValue R (knotType p)) d)
    (p : P) :
    ∃ terms : List (ℤ × P), SmallTerms size d terms ∧
      ∀ (C : Type w) [AddCommGroup C] (v : K → C), HasOrder R v →
        combinationValue (fun q => v (knotType q) - v R.unknot) terms =
          v (knotType p) - v R.unknot := by
  obtain ⟨terms, hs, hv⟩ := resolution_system_reconstruction R size knotType hd geometry p
  refine ⟨terms, hs, ?_⟩
  intro C inst v ho
  exact hv C (normalizeValue R v) (normalizeValue_hasOrder R v ho) (normalizeValue_normalized R v)

end KnotRemanence
