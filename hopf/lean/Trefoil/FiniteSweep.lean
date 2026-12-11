import TrexagonCompat
import Trefoil.GenericContacts

namespace Trefoil
open Set Filter
open scoped Topology

def AnchorChoice (K : AnalyticKnot) (skip : Set ℝ) : Prop :=
  ∀ B : Set ℝ, B.Countable → ∃ a∈Ico (0:ℝ) 1, a∉skip ∧ a∉B ∧ Exposed K a

theorem AnchorChoice.of_countable (K : AnalyticKnot) {skip : Set ℝ} (h : skip.Countable) :
    AnchorChoice K skip := by
  intro B hb
  obtain ⟨a,ha,out,ex⟩ := exposed_anchor K (skip∪B) (h.union hb)
  exact ⟨a,ha,fun m => out (.inl m),fun m => out (.inr m),ex⟩

theorem AnchorChoice.union_countable {K : AnalyticKnot} {skip C : Set ℝ} (h : AnchorChoice K skip)
    (hc : C.Countable) : AnchorChoice K (skip∪C) := by
  intro B hb
  obtain ⟨a,ha,out,other,ex⟩ := h (C∪B) (hc.union hb)
  exact ⟨a,ha,fun m => m.elim out (fun x => other (.inl x)),fun m => other (.inr m),ex⟩

theorem exposed_finite_sweep_with_choice (K : AnalyticKnot) (np : ¬LiesInPlane K) (skip : Set ℝ)
    (choose : AnchorChoice K skip) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧ {t ∈ Ioo a (a+1) | contact K a t}.Finite := by
  obtain ⟨bad,small,finite⟩ := generic_finite_contacts K np
  obtain ⟨a,ha,out,avoid,sup⟩ := choose bad small
  exact ⟨a,ha,out,sup,finite a ha avoid sup⟩

theorem exposed_finite_sweep (K : AnalyticKnot) (np : ¬LiesInPlane K) (skip : Set ℝ)
    (countable : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧ {t ∈ Ioo a (a+1) | contact K a t}.Finite :=
  exposed_finite_sweep_with_choice K np skip (.of_countable K countable)

structure TransitionConditions (K : AnalyticKnot) where
  bad : Set ℝ
  small : bad.Countable
  regular : ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
    ∀ t ∈ Ioo a (a+1), ¬contact K a t → ∀ᶠ s in 𝓝 t,
      ¬contact K a s → (IsUnknot (shortcut K a s) ↔ IsUnknot (shortcut K a t))
  localWitness : ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
    ∀ t ∈ Ioo a (a+1), contact K a t →
      (∀ᶠ s in 𝓝 t, s ∈ Ioo a (a+1) → contact K a s → s=t) →
      t ∈ closure (regularTimes K a True) → t ∈ closure (regularTimes K a False) →
      HasTrefoilHexagon K

theorem hexagon_of_transition_conditions (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (knotted : ¬IsUnknot (range K.curve)) (g : TransitionConditions K) : HasTrefoilHexagon K := by
  obtain ⟨a,ha,good,sup,fin⟩ := exposed_finite_sweep K np g.bad g.small
  obtain ⟨t,ht,ev,iso,yes,no⟩ := critical_contact_of_nontrivial K knotted ha fin (g.regular a ha good sup)
  exact g.localWitness a ha good sup t ht ev iso yes no

theorem main_of_transition_conditions
    (planarUnknot : ∀ K : AnalyticKnot, LiesInPlane K → IsUnknot (range K.curve))
    (geometry : ∀ K : AnalyticKnot, ¬LiesInPlane K → ¬IsUnknot (range K.curve) →
      Nonempty (TransitionConditions K)) : MainClaim := by
  intro K knotted
  have np : ¬LiesInPlane K := fun h => knotted (planarUnknot K h)
  obtain ⟨g⟩ := geometry K np knotted
  exact hexagon_of_transition_conditions K np knotted g

end Trefoil
