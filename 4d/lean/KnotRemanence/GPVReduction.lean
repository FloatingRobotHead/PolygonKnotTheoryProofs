module

public import KnotRemanence.SubdiagramInversion
public import Mathlib.GroupTheory.FreeAbelianGroup

@[expose] public section
namespace KnotRemanence

open Finset
noncomputable section

variable {A D G : Type*} [DecidableEq A] [AddCommGroup G]

/-- Restrictions remove ordinary arrows. Singular chords survive every restriction. -/
structure SubdiagramSystem (A D : Type*) [DecidableEq A] where
  arrows : D → Finset A
  chords : D → ℕ
  restrict : D → Finset A → D
  restrict_all : ∀ x, restrict x (arrows x) = x
  arrows_restrict : ∀ x s, s ⊆ arrows x → arrows (restrict x s) = s
  chords_restrict : ∀ x s, s ⊆ arrows x → chords (restrict x s) = chords x
  restrict_restrict : ∀ x s t, t ⊆ s → s ⊆ arrows x → restrict (restrict x s) t = restrict x t

def SubdiagramSystem.degree (B : SubdiagramSystem A D) (x : D) : ℕ :=
  (B.arrows x).card + B.chords x

def SubdiagramSystem.zeta (B : SubdiagramSystem A D) (x : D) : FreeAbelianGroup D :=
  ∑ s ∈ (B.arrows x).powerset, FreeAbelianGroup.of (B.restrict x s)

def SubdiagramSystem.coefficient (B : SubdiagramSystem A D) (f : D → G) (x : D) : G :=
  subdiagramCoefficient (fun s => f (B.restrict x s)) (B.arrows x)

theorem SubdiagramSystem.coefficient_restrict (B : SubdiagramSystem A D)
    (f : D → G) (x : D) (s : Finset A) (hs : s ⊆ B.arrows x) :
    B.coefficient f (B.restrict x s) = subdiagramCoefficient (fun t => f (B.restrict x t)) s := by
  unfold SubdiagramSystem.coefficient
  rw [B.arrows_restrict x s hs]
  apply subdiagramCoefficient_congr
  intro t ht
  rw [B.restrict_restrict x s t ht hs]

theorem SubdiagramSystem.evaluate_zeta (B : SubdiagramSystem A D) (f : D → G) (x : D) :
    FreeAbelianGroup.lift (B.coefficient f) (B.zeta x) = f x := by
  unfold SubdiagramSystem.zeta
  simp only [map_sum,FreeAbelianGroup.lift_apply_of]
  calc
    _ = ∑ s ∈ (B.arrows x).powerset,
        subdiagramCoefficient (fun t => f (B.restrict x t)) s := by
      apply Finset.sum_congr rfl
      exact fun s hs => B.coefficient_restrict f x s (Finset.mem_powerset.mp hs)
    _ = _ := by rw [subdiagram_inversion,B.restrict_all]

theorem SubdiagramSystem.evaluate_zeta_linear (B : SubdiagramSystem A D) (f : D → G)
    (x : FreeAbelianGroup D) :
    FreeAbelianGroup.lift (B.coefficient f) (FreeAbelianGroup.lift B.zeta x) =
      FreeAbelianGroup.lift f x := by
  have h : (FreeAbelianGroup.lift (B.coefficient f)).comp (FreeAbelianGroup.lift B.zeta) =
      FreeAbelianGroup.lift f := by
    apply FreeAbelianGroup.lift_ext
    intro y
    simpa using B.evaluate_zeta f y
  exact congrArg (fun F : FreeAbelianGroup D →+ G => F x) h

/-- The split of the unsigned subdiagram expansion around one local move.
The full arrow set belongs to the affected part. The complementary terms
survive unchanged. This is the local combinatorial identity of GPV §4.H. -/
def SubdiagramSystem.LocalSplit (B : SubdiagramSystem A D)
    (P Q : D → FreeAbelianGroup D) (x : D) : Prop :=
  ∃ affected : Finset (Finset A),
    affected ⊆ (B.arrows x).powerset ∧ B.arrows x ∈ affected ∧
    FreeAbelianGroup.lift B.zeta (P x) =
      FreeAbelianGroup.lift Q (∑ s ∈ affected, FreeAbelianGroup.of (B.restrict x s)) +
        ∑ s ∈ (B.arrows x).powerset \ affected, FreeAbelianGroup.of (B.restrict x s)

theorem SubdiagramSystem.sum_split (B : SubdiagramSystem A D)
    (f : D → G) (x : D) (u : Finset (Finset A)) (hu : u ⊆ (B.arrows x).powerset) :
    (∑ s ∈ u, f (B.restrict x s)) + (∑ s ∈ (B.arrows x).powerset \ u, f (B.restrict x s)) =
      ∑ s ∈ (B.arrows x).powerset, f (B.restrict x s) := by
  rw [add_comm,Finset.sum_sdiff hu]

/-- The move-splitting identity gives conservation of signed deletion
coefficients, by induction on the number of ordinary arrows. -/
theorem SubdiagramSystem.coefficient_move_invariant (B : SubdiagramSystem A D)
    (P Q : D → FreeAbelianGroup D) (f : D → G)
    (hP : ∀ x, FreeAbelianGroup.lift f (P x) = f x)
    (hPQ : ∀ x, B.LocalSplit P Q x) (x : D) :
    FreeAbelianGroup.lift (B.coefficient f) (Q x) = B.coefficient f x := by
  classical
  suffices h : ∀ n x, (B.arrows x).card = n →
      FreeAbelianGroup.lift (B.coefficient f) (Q x) = B.coefficient f x from h _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    obtain ⟨u,hu,htop,hz⟩ := hPQ x
    let w := B.coefficient f
    let W := FreeAbelianGroup.lift w
    have heq := congrArg W hz
    change W (FreeAbelianGroup.lift B.zeta (P x)) =
      W (FreeAbelianGroup.lift Q (∑ s ∈ u, FreeAbelianGroup.of (B.restrict x s)) +
        ∑ s ∈ (B.arrows x).powerset \ u, FreeAbelianGroup.of (B.restrict x s)) at heq
    have he : f x = (∑ s ∈ u, W (Q (B.restrict x s))) +
        (∑ s ∈ (B.arrows x).powerset \ u, w (B.restrict x s)) := by
      have hleft : W (FreeAbelianGroup.lift B.zeta (P x)) = f x :=
        (B.evaluate_zeta_linear f (P x)).trans (hP x)
      rw [hleft] at heq
      simpa only [map_add,map_sum,FreeAbelianGroup.lift_apply_of, W] using heq
    have hsum : (∑ s ∈ u, W (Q (B.restrict x s))) = ∑ s ∈ u, w (B.restrict x s) := by
      exact add_right_cancel (he.symm.trans
        (((B.sum_split w x u hu).trans (by
          simpa only [SubdiagramSystem.zeta,map_sum,FreeAbelianGroup.lift_apply_of] using
            B.evaluate_zeta f x)).symm))
    have hproper (s : Finset A) (hs : s ∈ u.erase (B.arrows x)) :
        W (Q (B.restrict x s)) = w (B.restrict x s) := by
      have hsub := Finset.mem_powerset.mp (hu (Finset.mem_of_mem_erase hs))
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Finset.ne_of_mem_erase hs⟩)
      rw [hx] at hlt
      exact ih s.card hlt _ (congrArg Finset.card (B.arrows_restrict x s hsub))
    have hum : W (Q (B.restrict x (B.arrows x))) = w (B.restrict x (B.arrows x)) := by
      have hl := Finset.sum_erase_add u (fun s => W (Q (B.restrict x s))) htop
      have hr := Finset.sum_erase_add u (fun s => w (B.restrict x s)) htop
      have hc := Finset.sum_congr rfl hproper
      exact add_left_cancel (hl.trans (hsum.trans (hr.symm.trans (by rw [hc]))))
    simpa only [B.restrict_all] using hum

/-- A finite integer expansion for each arrow move. Well-foundedness applies
only to nonterminal diagrams and does not require the degree to decrease. -/
structure DiagramReduction (D : Type*) where
  descending : D → Prop
  step : D → List (ℤ × D)
  earlier : D → D → Prop
  wf : WellFounded earlier
  step_earlier : ∀ x, ¬ descending x → ∀ t ∈ step x, earlier t.2 x

def DiagramReduction.evalStep (M : DiagramReduction D) (f : D → G) (x : D) : G :=
  ((M.step x).map (fun t => t.1 • f t.2)).sum

def DiagramReduction.formalStep (M : DiagramReduction D) (x : D) : FreeAbelianGroup D :=
  M.evalStep FreeAbelianGroup.of x

theorem DiagramReduction.eval_formalStep (M : DiagramReduction D) (f : D → G) (x : D) :
    FreeAbelianGroup.lift f (M.formalStep x) = M.evalStep f x := by
  simp [DiagramReduction.formalStep,DiagramReduction.evalStep,map_list_sum,List.map_map,Function.comp_def,map_zsmul]

/-- On descending diagrams the extension is constant on the subdiagram
interval, since all ordinary arrows are ignored and the chord part remains. -/
theorem SubdiagramSystem.descending_coefficient_zero (B : SubdiagramSystem A D)
    (f : D → G) (x : D) (h : ∀ s ⊆ B.arrows x, f (B.restrict x s) = f x)
    (ha : (B.arrows x).Nonempty) : B.coefficient f x = 0 := by
  unfold SubdiagramSystem.coefficient
  rw [subdiagramCoefficient_congr _ (fun _ => f x) _ h,subdiagramCoefficient_const _ ha]

/-- The degree bound survives the descending reduction. The proof uses the
nondecreasing total degree of each move and the bound on singular chords. -/
theorem SubdiagramSystem.high_coefficient_zero (B : SubdiagramSystem A D)
    (M : DiagramReduction D) (f : D → G) (d : ℕ)
    (hchords : ∀ x, B.chords x ≤ d)
    (hdesc : ∀ x, M.descending x → ∀ s ⊆ B.arrows x, f (B.restrict x s) = f x)
    (hdeg : ∀ x, ¬ M.descending x → ∀ t ∈ M.step x, B.degree x ≤ B.degree t.2)
    (hinv : ∀ x, M.evalStep (B.coefficient f) x = B.coefficient f x) :
    ∀ x, d < B.degree x → B.coefficient f x = 0 := by
  intro x
  induction x using M.wf.induction with
  | h x ih =>
    intro hx
    by_cases h : M.descending x
    · apply B.descending_coefficient_zero f x (hdesc x h)
      apply Finset.card_pos.mp
      have hc := hchords x
      simp only [SubdiagramSystem.degree] at hx
      omega
    · rw [← hinv x]
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      rw [ih t.2 (M.step_earlier x h t ht) (hx.trans_le (hdeg x h t ht)),smul_zero]

/-- The classical degree argument once the two geometric reduction operators
and their local split are available. -/
theorem SubdiagramSystem.bounded_coefficients_of_reduction (B : SubdiagramSystem A D)
    (P : D → FreeAbelianGroup D) (Q : DiagramReduction D) (f : D → G) (d : ℕ)
    (hP : ∀ x, FreeAbelianGroup.lift f (P x) = f x)
    (hPQ : ∀ x, B.LocalSplit P Q.formalStep x)
    (hchords : ∀ x, B.chords x ≤ d)
    (hdesc : ∀ x, Q.descending x → ∀ s ⊆ B.arrows x, f (B.restrict x s) = f x)
    (hdeg : ∀ x, ¬ Q.descending x → ∀ t ∈ Q.step x, B.degree x ≤ B.degree t.2) :
    ∀ x, d < B.degree x → B.coefficient f x = 0 := by
  apply B.high_coefficient_zero Q f d hchords hdesc hdeg
  intro x
  rw [← Q.eval_formalStep]
  exact B.coefficient_move_invariant P Q.formalStep f hP hPQ x

theorem SubdiagramSystem.bounded_subdiagram_sum (B : SubdiagramSystem A D)
    (f : D → G) (d : ℕ) (x : D) (hz : ∀ y, d < B.degree y → B.coefficient f y = 0) :
    f x = ∑ s ∈ (B.arrows x).powerset.filter (fun s => s.card ≤ d),
      B.coefficient f (B.restrict x s) := by
  symm
  calc
    _ = ∑ s ∈ (B.arrows x).powerset.filter (fun s => s.card ≤ d),
        subdiagramCoefficient (fun t => f (B.restrict x t)) s := by
      apply Finset.sum_congr rfl
      intro s hs
      exact B.coefficient_restrict f x s (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
    _ = _ := by
      rw [subdiagram_inversion_truncated,B.restrict_all]
      intro s hs hsd
      rw [← B.coefficient_restrict f x s hs]
      apply hz
      simp only [SubdiagramSystem.degree,B.arrows_restrict _ _ hs]
      omega

end
end KnotRemanence
