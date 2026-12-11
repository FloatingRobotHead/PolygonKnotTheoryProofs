import TrexagonCompat
import Trefoil.TerminalCap
import Trefoil.Anchor
import Trefoil.Incidence
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Trefoil
open Set Filter
open scoped Topology RealInnerProductSpace

def Exposed (K : AnalyticKnot) (a : ℝ) : Prop :=
  ∃ n : Space, ⟪n, deriv K.curve a⟫ = 0 ∧ ∀ t, K.curve t ≠ K.curve a →
    ⟪n, K.curve t⟫ < ⟪n, K.curve a⟫

theorem critical_contact (K : AnalyticKnot) (a : ℝ)
    (finite : {t ∈ Ioo a (a+1) | contact K a t}.Finite)
    (both : (regularTimes K a True).Nonempty ∧ (regularTimes K a False).Nonempty)
    (stable : ∀ t ∈ Ioo a (a+1), ¬ contact K a t → ∀ᶠ s in 𝓝 t,
      ¬ contact K a s → (IsUnknot (shortcut K a s) ↔ IsUnknot (shortcut K a t))) :
    ∃ t ∈ Ioo a (a+1), contact K a t ∧
      (∀ᶠ s in 𝓝 t, s ∈ Ioo a (a+1) → contact K a s → s = t) ∧
      t ∈ closure (regularTimes K a True) ∧ t ∈ closure (regularTimes K a False) := by
  classical
  let I := Ioo a (a+1)
  let S := {t ∈ I | contact K a t}
  let U := regularTimes K a True
  let N := regularTimes K a False
  have covers : I ∩ Sᶜ ⊆ U ∪ N := by
    rintro t ⟨ht,hs⟩
    have hreg : ¬ contact K a t := fun h => hs ⟨ht,h⟩
    by_cases hu : IsUnknot (shortcut K a t)
    · exact Or.inl ⟨ht,hreg,iff_true_intro hu⟩
    · exact Or.inr ⟨ht,hreg,iff_false_intro hu⟩
  have cover : I ⊆ closure U ∪ closure N := by
    rw [← closure_union]
    exact ((finite.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo).trans
      (closure_mono covers)
  obtain ⟨u,hu⟩ := both.1
  obtain ⟨v,hv⟩ := both.2
  obtain ⟨t,ht,hU,hN⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo
    (closure U) (closure N) isClosed_closure isClosed_closure cover
    ⟨u,hu.1,subset_closure hu⟩ ⟨v,hv.1,subset_closure hv⟩
  have isContact : contact K a t := by
    by_contra h
    have ev := stable t ht h
    obtain ⟨r, hr, er⟩ := ((mem_closure_iff_frequently.mp hU).and_eventually ev).exists
    obtain ⟨s, hs, es⟩ := ((mem_closure_iff_frequently.mp hN).and_eventually ev).exists
    exact hs.2.2.mp ((es hs.2.1).mpr ((er hr.2.1).mp (hr.2.2.mpr trivial)))
  have otherClosed : IsClosed (S \ {t}) := (finite.diff (t := {t})).isClosed
  have outside : t ∈ (S \ {t})ᶜ := by simp
  have near := otherClosed.isOpen_compl.mem_nhds outside
  refine ⟨t,ht,isContact,?_,hU,hN⟩
  filter_upwards [near] with s hs
  intro hI hC
  by_contra ne
  exact hs ⟨⟨hI,hC⟩,ne⟩

structure SweepConditions (K : AnalyticKnot) where
  bad : Set ℝ
  small : bad.Countable
  lines : ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
    ∃ D : Finset Space, ∀ t ∈ Ioo a (a+1), contact K a t →
      ∃ d ∈ D, ∃ s : ℝ, K.curve t = K.curve a + s • d
  regular : ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
    ∀ t ∈ Ioo a (a+1), ¬ contact K a t → ∀ᶠ s in 𝓝 t,
      ¬ contact K a s → (IsUnknot (shortcut K a s) ↔ IsUnknot (shortcut K a t))
  localWitness : ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
    ∀ t ∈ Ioo a (a+1), contact K a t →
      (∀ᶠ s in 𝓝 t, s ∈ Ioo a (a+1) → contact K a s → s = t) →
      t ∈ closure (regularTimes K a True) → t ∈ closure (regularTimes K a False) →
      HasTrefoilHexagon K

structure ContactGeometry (K : AnalyticKnot) extends SweepConditions K where
  caps : ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
    (regularTimes K a True).Nonempty ∧ (regularTimes K a False).Nonempty

theorem main_of_contact_geometry
    (geometry : ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) → Nonempty (ContactGeometry K)) :
    MainClaim := by
  intro K hk
  obtain ⟨g⟩ := geometry K hk
  obtain ⟨a,ha,avoid,support⟩ := exposed_anchor K g.bad g.small
  obtain ⟨D,cover⟩ := g.lines a ha avoid support
  obtain ⟨t,ht,event,iso,yes,no⟩ := critical_contact K a (finite_contact_times K a D cover)
    (g.caps a ha avoid support) (g.regular a ha avoid support)
  exact g.localWitness a ha avoid support t ht event iso yes no

theorem critical_contact_of_nontrivial (K : AnalyticKnot) (nontrivial : ¬IsUnknot (range K.curve))
    {a : ℝ} (ha : a ∈ Ico 0 1) (finite : {t ∈ Ioo a (a+1) | contact K a t}.Finite)
    (stable : ∀ t ∈ Ioo a (a+1), ¬contact K a t → ∀ᶠ s in 𝓝 t,
      ¬contact K a s → (IsUnknot (shortcut K a s) ↔ IsUnknot (shortcut K a t))) :
    ∃ t ∈ Ioo a (a+1), contact K a t ∧
      (∀ᶠ s in 𝓝 t, s ∈ Ioo a (a+1) → contact K a s → s=t) ∧
      t ∈ closure (regularTimes K a True) ∧ t ∈ closure (regularTimes K a False) :=
  critical_contact K a finite ⟨Cap.initial_regular_time K a,Cap.terminal_regular_time K nontrivial ha⟩ stable

theorem main_of_sweep_conditions
    (geometry : ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) → Nonempty (SweepConditions K)) :
    MainClaim := by
  apply main_of_contact_geometry
  intro K hK
  obtain ⟨g⟩ := geometry K hK
  exact ⟨⟨g,fun a ha _ _ =>
    ⟨Cap.initial_regular_time K a,Cap.terminal_regular_time K hK ha⟩⟩⟩

end Trefoil
