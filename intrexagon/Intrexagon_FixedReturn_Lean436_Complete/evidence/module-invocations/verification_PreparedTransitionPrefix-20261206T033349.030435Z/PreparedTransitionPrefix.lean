import Trefoil.Chunk9Assembly

namespace Trefoil.OneHole.Extraction
open Set Filter Chunk9
open scoped Topology
open private fixed_site_of_finite finite_physicalSites from PhysicalEventApproximation
noncomputable section

/-- A specified change of unknot status in the original shortcut family. -/
structure ShortcutTransition (K : AnalyticKnot) (a t : ℝ) where
  p : ℝ
  q : ℝ
  times : a < p ∧ p < t ∧ t < q ∧ q < a + 1
  before : ∀ s ∈ Ico p t, ¬contact K a s ∧ IsUnknot (shortcut K a s)
  after : ∀ s ∈ Ioc t q, ¬contact K a s ∧ ¬IsUnknot (shortcut K a s)

/-- A contact follows from the actual change, rather than being a separate
assumption on the transition. -/
theorem ShortcutTransition.contact {K : AnalyticKnot} {a t : ℝ}
    (T : ShortcutTransition K a t) (ha : a ∈ Ico (0 : ℝ) 1)
    (fans : ∀ s ∈ Ioo a (a + 1), Nonempty (Slide.SourceFan K a s)) :
    contact K a t := by
  by_contra missing
  have motion (s : ℝ) (hs : s ∈ Icc T.p T.q) :
      ∀ᶠ u in 𝓝 s, AmbientIsotopic (shortcut K a s) (shortcut K a u) := by
    have turn : s ∈ Ioo a (a + 1) :=
      ⟨T.times.1.trans_le hs.1, hs.2.trans_lt T.times.2.2.2⟩
    obtain ⟨F⟩ := fans s turn
    apply F.regular_motion ha
    rcases lt_trichotomy s t with left | same | right
    · exact (T.before s ⟨hs.1, left⟩).1
    · simpa only [same] using missing
    · exact (T.after s ⟨right, hs.2⟩).1
  have pq : T.p < T.q := T.times.2.1.trans T.times.2.2.1
  have same := motion_on_connected isPreconnected_Icc motion
    (left_mem_Icc.mpr pq.le) (right_mem_Icc.mpr pq.le)
  exact (T.after T.q ⟨T.times.2.2.1, le_rfl⟩).2
    (same.symm.trans (T.before T.p ⟨le_rfl, T.times.2.1⟩).2)

/-- One physical site recurs at every scale at the specified transition. -/
theorem ShortcutTransition.selected {K : AnalyticKnot} {a t : ℝ}
    (T : ShortcutTransition K a t) (np : ¬LiesInPlane K)
    (ha : a ∈ Ico (0 : ℝ) 1) (ex : Exposed K a)
    (fans : ∀ s ∈ Ioo a (a + 1), Nonempty (Slide.SourceFan K a s)) :
    ∃ i : ℝ, Selected K a t i := by
  have hit := T.contact ha fans
  suffices recurring : ∃ i ∈ physicalSites K a t, LossAtAllScales K a t i by
    obtain ⟨i, active, loss⟩ := recurring
    exact ⟨i, ⟨ha, ex, hit, active, loss⟩⟩
  apply fixed_site_of_finite (finite_physicalSites K a t)
    (P := fun i ε => ∃ E : Event K, LocalizedLoss K a t i ε E)
    (fun _ _ _ le ⟨E, h⟩ => ⟨E, h.mono le⟩)
  intro ε hε
  obtain ⟨p', ll, lt⟩ := nonempty_Ioo.mpr
    (max_lt T.times.2.1 (show t - ε < t by linarith))
  obtain ⟨R, tR, rr⟩ := nonempty_Ioo.mpr
    (lt_min T.times.2.2.1 (show t < t + ε by linarith))
  have pp := (le_max_left ..).trans_lt ll
  have lo := (le_max_right ..).trans_lt ll
  have Rq := rr.trans_le (min_le_left ..)
  have hi := rr.trans_le (min_le_right ..)
  have Ra := Rq.trans T.times.2.2.2
  obtain ⟨L, hL, D, room, sites⟩ := resolve_physical_event_localized K np ha lt tR Ra hit
    (fun s hs => (T.before s ⟨pp.le.trans hs.1, hs.2⟩).1)
    (fun s hs => (T.after s ⟨hs.1, hs.2.trans Rq.le⟩).1) ε hε
  have aL := (T.times.1.trans pp).trans hL.1
  have LR := hL.2.trans tR
  have fan (b : ℝ) (hb : b ∈ Icc L R) : Nonempty (Slide.SourceFan K a b) :=
    fans b ⟨aL.trans_le hb.1, hb.2.trans_lt Ra⟩
  have inside : D.events ⊆ Ioo L R := by
    intro b e
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp e
    exact D.interiorTimes i hi h
  have lh := T.before L ⟨(pp.trans hL.1).le, hL.2⟩
  have rh := T.after R ⟨tR, Rq.le⟩
  obtain ⟨b, ev, P, Q, LP, Pb, bQ, QR, only, yes, no⟩ := first_ordinary_loss LR D.family
    D.events_finite inside (fun b hb reg => D.regular_motion ha Ra hb (fan b hb).some reg)
    (D.left.symm.trans lh.2) (fun h => rh.2 (D.right.trans h))
  let E : Event K := ⟨a, L, R, b, P, Q, D, ha, ⟨aL, LP, Pb, bQ, QR, Ra⟩,
    ev, only, yes, no,
    D.punctured_motion ha Ra ev (fan b (Ioo_subset_Icc_self (inside ev))).some⟩
  obtain ⟨i, ii, ei⟩ := mem_iUnion₂.mp ev
  have orig := D.originalRegularAtEvents i ii b ei
  refine ⟨i, (sites i).mp ii, E, rfl, ⟨lo.trans hL.1, hL.2, tR, hi⟩,
    ⟨fun eq => orig ((show b = t from eq).symm ▸ hit), orig⟩,
    fun s hs => T.before s ⟨(pp.trans hL.1).le.trans hs.1, hs.2⟩,
    fun s hs => T.after s ⟨hs.1, hs.2.trans Rq.le⟩, room, sites, ⟨ii, ei⟩⟩


#print axioms ShortcutTransition.contact
#print axioms ShortcutTransition.selected
end
end Trefoil.OneHole.Extraction
