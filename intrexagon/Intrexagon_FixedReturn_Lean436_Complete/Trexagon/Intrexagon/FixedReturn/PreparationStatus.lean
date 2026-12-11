import Intrexagon.FixedReturn.PreparationReturn
import IntrexagonPreparedEvent436

/-!
# Fixing a generic return with opposite original and edited statuses

The existing local preparation supplies a moving-return crossing away from
the original physical transition.  On one side of that crossing the
original and fully edited shortcuts have opposite statuses.  A generic
return is chosen inside that open interval and then remains fixed.

This module reuses the earlier local preparation of private cuts, including
its constructed good-plane witnesses. It does not use an older final
intrexagon theorem, and it does not assert that the old cutting planes
already contain the newly fixed return endpoint.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

/-- A localized edited crossing occurs strictly to one side of the
original transition.  An open interval on the appropriate side has
opposite original and edited knot statuses and no edited collision. -/
theorem LocalizedLoss.opposite_interval
    {K : AnalyticKnot} {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) :
    ∃ lower upper : ℝ, lower < upper ∧ Ioo lower upper ⊆ Ioo E.L E.R ∧
      ∀ f ∈ Ioo lower upper, f ∉ E.D.events ∧ ¬contact K a f ∧
        ((IsUnknot (shortcut K a f) ∧ ¬IsUnknot (E.D.family f)) ∨
          (¬IsUnknot (shortcut K a f) ∧ IsUnknot (E.D.family f))) := by
  obtain ⟨_,Lp,pb,bq,qR,_⟩ := E.times
  rcases lt_or_gt_of_ne loc.regular.1 with before | after
  · refine ⟨E.b,min E.q t,lt_min bq before,?_,?_⟩
    · intro f hf
      exact ⟨(Lp.trans pb).trans hf.1,(hf.2.trans_le (min_le_left _ _)).trans qR⟩
    · intro f hf
      have inEvent : f ∈ Ioo E.p E.q :=
        ⟨pb.trans hf.1,hf.2.trans_le (min_le_left _ _)⟩
      have original := loc.before f
        ⟨((Lp.trans pb).trans hf.1).le,hf.2.trans_le (min_le_right _ _)⟩
      exact ⟨fun event => hf.1.ne' ((E.isolated f inEvent).mp event),original.1,
        Or.inl ⟨original.2,E.after f ⟨hf.1,inEvent.2⟩⟩⟩
  · refine ⟨max E.p t,E.b,max_lt pb after,?_,?_⟩
    · intro f hf
      exact ⟨Lp.trans ((le_max_left _ _).trans_lt hf.1),hf.2.trans (bq.trans qR)⟩
    · intro f hf
      have inEvent : f ∈ Ioo E.p E.q :=
        ⟨(le_max_left _ _).trans_lt hf.1,hf.2.trans bq⟩
      have original := loc.after f
        ⟨(le_max_right _ _).trans_lt hf.1,(hf.2.trans (bq.trans qR)).le⟩
      exact ⟨fun event => hf.2.ne ((E.isolated f inEvent).mp event),original.1,
        Or.inr ⟨original.2,E.before f ⟨inEvent.1,hf.2⟩⟩⟩

/-- Choose the terminal from the dense generic set while preserving the
opposite statuses of the two actual traces at that same terminal. -/
theorem LocalizedLoss.generic_fixed_return_opposite
    {K : AnalyticKnot} {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) (nonplanar : ¬LiesInPlane K)
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable) :
    ∃ f ∈ Ioo E.L E.R, |f-t| < ε ∧ ReturnCenter K a f ∧ f ∉ E.D.events ∧
      ((IsUnknot (shortcut K a f) ∧ ¬IsUnknot (E.D.family f)) ∨
        (¬IsUnknot (shortcut K a f) ∧ IsUnknot (E.D.family f))) := by
  obtain ⟨lower,upper,order,inside,statuses⟩ := LocalizedLoss.opposite_interval loc
  obtain ⟨f,near,generic⟩ := choose_return_center_in_interval K nonplanar anchor_partners order
  have hf := inside near
  obtain ⟨regular,_,opposite⟩ := statuses f near
  refine ⟨f,hf,abs_lt.mpr ⟨?_,?_⟩,generic,regular,opposite⟩
  · linarith [loc.bracket.1,hf.1]
  · linarith [loc.bracket.2.2.2,hf.2]

/-- Starting with any knotted analytic curve, arbitrarily small actual
private edits can be compared with the original shortcut at one generic
fixed terminal, with opposite statuses there. Their old cutting planes
are not claimed to be planes through that new terminal. -/
theorem prepared_fixed_return_opposite_at_all_scales
    (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve)) :
    ∃ a ∈ Ico (0:ℝ) 1, Exposed K a ∧
      (Intrexagon.obstructedSecants K a).Countable ∧
    ∃ t ∈ Ioo a (a+1), contact K a t ∧
    ∃ i ∈ physicalSites K a t,
      ∀ ε > (0:ℝ), ∃ (E : Event K) (f : ℝ),
        LocalizedLoss K a t i ε E ∧ Intrexagon.SourceCutGraphs E.D ∧
        f ∈ Ioo E.L E.R ∧ |f-t| < ε ∧ ReturnCenter K a f ∧ f ∉ E.D.events ∧
        ((IsUnknot (shortcut K a f) ∧ ¬IsUnknot (E.D.family f)) ∨
          (¬IsUnknot (shortcut K a f) ∧ IsUnknot (E.D.family f))) := by
  obtain ⟨bad,_,centers,a,ha,exposed,_,t,turn,physical,i,site,prepared⟩ :=
    Intrexagon.prepared_loss_at_all_scales K knotted
  obtain ⟨E,loc,_,_,_,planes,_⟩ := prepared 1 zero_lt_one
  obtain ⟨plane,onA,_,_⟩ := planes i loc.active.1
  have anchor : E.a = a := loc.anchor
  have outside : a ∉ bad := fun ha => plane.avoids a ha
    (by simpa only [anchor] using onA)
  have anchorPartners := centers a outside
  refine ⟨a,ha,exposed,anchorPartners,t,turn,physical,i,site,?_⟩
  intro ε positive
  obtain ⟨E,loc,_,_,_,_,graphs⟩ := prepared ε positive
  obtain ⟨f,inInterval,near,generic,regular,opposite⟩ :=
    LocalizedLoss.generic_fixed_return_opposite loc (nonplanar_of_knotted K knotted) anchorPartners
  exact ⟨E,f,loc,graphs,inInterval,near,generic,regular,opposite⟩

end
end Trefoil.FixedReturn
