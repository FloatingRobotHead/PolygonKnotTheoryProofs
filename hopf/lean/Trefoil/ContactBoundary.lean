import TrexagonCompat
import Trefoil.ContactBranch

namespace Trefoil
open Set Filter
open scoped Topology

def spectatorTangentTime (K : AnalyticKnot) (a b : ℝ) : Prop :=
  ∃ u ∈ Ioo a b, ∃ z ∈ Ioo (0:ℝ) 1, K.curve u=edge (K.curve a) (K.curve b) z ∧ endpointTangent K a u

theorem finite_spectator_tangent_times (K : AnalyticKnot) (a : ℝ) :
    {b ∈ Ioo a (a+1) | spectatorTangentTime K a b}.Finite := by
  have fin := (finite_endpoint_tangents K a a (a+1)).biUnion
    (fun u _ => finite_line_hits K (K.curve a) (deriv K.curve u) a (a+1))
  apply fin.subset
  rintro b ⟨hb,u,hu,z,hz,E,c,tan⟩
  refine mem_iUnion₂.mpr ⟨u,⟨⟨hu.1.le,(hu.2.trans hb.2).le⟩,c,tan⟩,Ioo_subset_Icc_self hb,c/z,?_⟩
  have eq : z • (K.curve b-K.curve a)=c • deriv K.curve u := by rw [←tan,E];unfold edge;module
  have moved := congrArg (fun v : Space => z⁻¹ • v) eq
  try dsimp only at moved
  rw [smul_smul,inv_mul_cancel₀ hz.1.ne',one_smul,smul_smul] at moved
  rw [div_eq_inv_mul,←moved];abel

theorem generic_accumulation_alternative (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      let C := {t ∈ Ioo a (a+1) | contact K a t}
      IsCompact C ∧ ∀ b, AccPt b (𝓟 C) → b ∈ interior C ∨ spectatorTangentTime K a b := by
  obtain ⟨bad,finite,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  obtain ⟨bad',finite',compact⟩ := generic_contact_compactness K np
  refine ⟨bad ∪ bad',finite.union finite',?_⟩
  intro a ha good support
  have ga : a ∉ bad := fun h => good (Or.inl h)
  have gb : a ∉ bad' := fun h => good (Or.inr h)
  obtain ⟨comp,_⟩ := compact a ha gb support
  refine ⟨comp,?_⟩
  intro b acc
  have cl := mem_closure_iff_frequently.mpr ((accPt_iff_frequently.mp acc).mono (fun _ h => h.2))
  have I := (comp.isClosed.closure_eq ▸ cl).1
  have restricted : b ∈ closure {t ∈ Ioo a (a+1) | t ∈ ({b}ᶜ : Set ℝ) ∧ contact K a t} :=
    mem_closure_iff_frequently.mpr ((accPt_iff_frequently.mp acc).mono (fun _ ⟨ne,i,c⟩ => ⟨i,ne,c⟩))
  obtain ⟨u,hu,z,hz,E,H⟩ | ⟨tan,no⟩ := lift_contact_limit K {b}ᶜ ha support I restricted
  · by_cases tang : endpointTangent K a u
    · exact Or.inr ⟨u,hu,z,hz,E,tang⟩
    · left
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [isOpen_Ioo.mem_nhds I,contact_interval_of_regular_spectator K ha I hu hz E tang H] with t ht c using ⟨ht,c⟩
  · exact (no (jets a ha ga b I tan)).elim

theorem generic_finite_boundary_accumulations (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      let C := {t ∈ Ioo a (a+1) | contact K a t}
      {b ∈ frontier C | AccPt b (𝓟 C)}.Finite := by
  obtain ⟨bad,finite,A⟩ := generic_accumulation_alternative K np
  refine ⟨bad,finite,?_⟩
  intro a ha good exposed
  obtain ⟨comp,alt⟩ := A a ha good exposed
  apply (finite_spectator_tangent_times K a).subset
  rintro b ⟨front,acc⟩
  exact ⟨(comp.isClosed.closure_eq ▸ front.1).1,(alt b acc).resolve_left front.2⟩

theorem generic_finite_contact_test (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      let C := {t ∈ Ioo a (a+1) | contact K a t}
      C.Finite ↔ interior C=∅ ∧ ∀ b ∈ C, spectatorTangentTime K a b →
        ∀ᶠ s in 𝓝 b, s∈C → s=b := by
  obtain ⟨bad,finite,A⟩ := generic_accumulation_alternative K np
  refine ⟨bad,finite,?_⟩
  intro a ha good exposed
  dsimp only
  let C := {t ∈ Ioo a (a+1) | contact K a t}
  obtain ⟨comp,alt⟩ := A a ha good exposed
  constructor
  · intro fin
    refine ⟨interior_eq_empty_iff_dense_compl.mpr (fin.countable.dense_compl ℝ),?_⟩
    intro b _ _
    have free : b ∈ (C \ {b})ᶜ := by simp
    filter_upwards [(fin.diff (t := {b})).isClosed.isOpen_compl.mem_nhds free] with s h sc
    exact Classical.byContradiction (fun ne => h ⟨sc,ne⟩)
  · rintro ⟨noIntervals,isolate⟩
    apply Classical.byContradiction
    intro inf
    obtain ⟨b,hb,acc⟩ := (show C.Infinite from inf).exists_accPt_of_subset_isCompact comp Subset.rfl
    have tan := (alt b acc).resolve_left (fun h => (show b ∈ (∅ : Set ℝ) from noIntervals ▸ h))
    obtain ⟨s,⟨ne,c⟩,iso⟩ := ((accPt_iff_frequently.mp acc).and_eventually (isolate b hb tan)).exists
    exact ne (iso c)

end Trefoil
