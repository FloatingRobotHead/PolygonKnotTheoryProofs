module
public import KnotRemanence.GPVActiveArrow
public import KnotRemanence.ResolutionTransport

@[expose] public section
namespace KnotRemanence
noncomputable section
variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]

theorem MixedGauss.resolve_comm (D : MixedGauss A) {a c : A} (h : a ≠ c)
    (b e : Bool) :
    (D.resolve a b).resolve c e = (D.resolve c e).resolve a b := by
  ext : 1
  · funext k
    by_cases ha : k = a
    · subst k
      simp [MixedGauss.resolve,MixedGauss.setMark,Function.update_of_ne h]
    by_cases hc : k = c
    · subst k
      simp [MixedGauss.resolve,MixedGauss.setMark,Function.update_of_ne h.symm]
    · simp [MixedGauss.resolve,MixedGauss.setMark,Function.update_of_ne ha,
        Function.update_of_ne hc,h,h.symm]
  · rfl

/-- The singular extension evaluates every listed crossing by the
positive-minus-negative rule. The list records the order of evaluation. -/
def MixedGauss.resolutionValue (v : MixedGauss A → G) : List A → MixedGauss A → G
  | [], D => v D
  | a :: l, D => resolutionValue v l (D.resolve a true) -
      resolutionValue v l (D.resolve a false)

/-- Resolving two distinct crossings commutes inside the singular extension. -/
theorem MixedGauss.resolutionValue_swap (v : MixedGauss A → G)
    (l : List A) (D : MixedGauss A) (a c : A) :
    MixedGauss.resolutionValue v (a :: c :: l) D =
      MixedGauss.resolutionValue v (c :: a :: l) D := by
  by_cases h : a = c
  · subst c
    rfl
  simp only [MixedGauss.resolutionValue]
  rw [D.resolve_comm h true true,D.resolve_comm h true false,
    D.resolve_comm h false true,D.resolve_comm h false false]
  abel

/-- The singular extension is independent of the enumeration of crossings. -/
theorem MixedGauss.resolutionValue_perm (v : MixedGauss A → G)
    {l k : List A} (h : l.Perm k) (D : MixedGauss A) :
    MixedGauss.resolutionValue v l D = MixedGauss.resolutionValue v k D := by
  induction h generalizing D with
  | nil => rfl
  | cons a h ih =>
    simp only [MixedGauss.resolutionValue]
    rw [ih,ih]
  | swap a c l => exact MixedGauss.resolutionValue_swap v l D c a
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ D).trans (ih₂ D)

/-- Resolve any other singular crossings first or last. The marked
ordinary crossing obeys the signed skein identity in either case. -/
theorem MixedGauss.resolutionValue_arrow (v : MixedGauss A → G)
    (l : List A) (D : MixedGauss A) (a : A) {b e : Bool}
    (h : D.mark a = some (.arrow b e)) :
    MixedGauss.resolutionValue v l D =
      MixedGauss.resolutionValue v l (D.flip a) +
      (if e then (1 : ℤ) else -1) •
        MixedGauss.resolutionValue v (a :: l) (D.singularize a) := by
  have hs := D.resolve_singularize_same a h
  have ho := D.resolve_singularize_opposite a h
  cases e <;> simp_all [MixedGauss.resolutionValue]

/-- False chooses the positive resolution, as required by altSum. -/
def MixedGauss.resolveCube : (l : List A) → MixedGauss A → Cube l.length → MixedGauss A
  | [], D, _ => D
  | a :: l, D, b => MixedGauss.resolveCube l (D.resolve a (!b 0)) (fun i => b i.succ)

theorem MixedGauss.resolutionValue_eq_altSum (v : MixedGauss A → G)
    (l : List A) (D : MixedGauss A) :
    MixedGauss.resolutionValue v l D =
      altSum l.length (fun b => v (MixedGauss.resolveCube l D b)) := by
  induction l generalizing D with
  | nil => rfl
  | cons a l ih =>
    simp only [MixedGauss.resolutionValue,ih,List.length_cons,altSum,
      MixedGauss.resolveCube,cubeCons,Fin.cases_zero,Fin.cases_succ,Bool.not_false,Bool.not_true]

theorem altSum_cast_dimension {n k : ℕ} (h : n = k) (f : Cube n → G) :
    altSum n f = altSum k (fun b => f (fun i => b (Fin.cast h i))) := by
  cases h
  rfl

/-- The cutoff for a concrete enumeration follows from the original
finite type condition once closure matches its resolution faces. -/
theorem MixedGauss.resolutionValue_cutoff
    {K S : Type*} {d m : ℕ} (R : ResolutionSystem K S d)
    (close : MixedGauss A → K) (rel : K → K → Prop) (v : K → G)
    (hinv : ∀ x y, rel x y → v x = v y) (hv : HasOrder R v)
    (l : List A) (hlen : l.length = (d+1)+m) (D : MixedGauss A)
    (hfaces : ∀ x, ∃ s, ∀ y,
      rel (close (MixedGauss.resolveCube l D
        (fun i => joinResolutionCubes m (d+1) x y (Fin.cast hlen i))))
        (R.resolve s y)) :
    MixedGauss.resolutionValue (v ∘ close) l D = 0 := by
  rw [MixedGauss.resolutionValue_eq_altSum]
  have hh := higher_resolution_transport R close rel v hinv hv m
    (fun b => MixedGauss.resolveCube l D (fun i => b (Fin.cast hlen i))) hfaces
  rw [altSum_cast_dimension hlen]
  exact hh

end
end KnotRemanence
