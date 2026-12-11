import TrexagonCompat
import TrexagonAlignedLossExclusion
import Trefoil.CurvedRulingSelection
import Trefoil.MovingFocusCompletion
import TrexagonClassifiedTwoSiteCube
import TrexagonInvertedCubeConclusion
import ManuscriptStatement

/-!
# A fixed shortcut transition

This module keeps the supplied anchor, terminal time, and contact ruling fixed.
Its local theorem factors the finite-site selection and ruling classification
already used in the project. It does not import the main theorem module.
-/

namespace Trefoil.OneHole.Extraction

open Set Filter Chunk9 ProofBlocks RegressionHit
open scoped Topology
open private fixed_site_of_finite finite_physicalSites from PhysicalEventApproximation
open private focal_alternatives from Trefoil.ClassifiedLoss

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

/-- Classification at the supplied ruling, with no reselection of the anchor
or event. The bend hypothesis is used only in the rank-zero case. -/
theorem fixed_ruling_cases {K : AnalyticKnot} {a t : ℝ}
    (D : ContactRuling K a t) (ex : Exposed K a) (np : ¬LiesInPlane K)
    (turn : t ∈ Ioo a (a + 1))
    (bend : rulingDet K D.tracking.endpoint a = 0 →
      rulingBend K D.tracking.endpoint a ≠ 0) :
    rulingDet K D.tracking.endpoint a ≠ 0 ∨
      StationarySiteModels K a t ∨ Nonempty (RegressionHit D.tracking) := by
  classical
  by_cases rank : rulingDet K D.tracking.endpoint a = 0
  · rcases focal_alternatives D ex np with moving | fixed
    · exact .inr (.inr moving)
    · exact .inr (.inl (D.stationary_models_of_bend turn rank fixed (bend rank)))
  · exact .inl rank

/-- The remaining nonaligned rank-three case belongs to the same ruling. -/
theorem fixed_ruling_rank_three {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (D : ContactRuling K a t) (sel : Selected K a t i) (good : GoodPlaneAnchor K a)
    (bend : rulingDet K D.tracking.endpoint a = 0 →
      rulingBend K D.tracking.endpoint a ≠ 0) :
    rulingDet K D.tracking.endpoint a ≠ 0 ∧
      ¬Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t) := by
  have cases := fixed_ruling_cases D sel.exposed (nonplanar_of_knotted K knotted)
    sel.loss.in_source_turn bend
  have unaligned := DirectAligned.aligned_loss_excluded knotted free D sel good
  have ht := sel.loss.in_source_turn
  rcases cases with rank | stationary | moving
  · exact ⟨rank, unaligned⟩
  · exact (unaligned
      ((stationary_order_or_trefoil_of_models sel stationary).resolve_right free)).elim
  · obtain ⟨G⟩ := moving
    by_cases terminal : G.u = t
    · exact (unaligned (G.endpoint_alignment_original D terminal sel.anchor ht free)).elim
    by_cases retained : G.u ∈ physicalSites K a t
    · exact (unaligned (G.retained_alignment D sel.anchor ht retained free)).elim
    · exact ((G.unretained_excludes_loss sel.anchor sel.exposed ht terminal retained) sel.loss).elim

/-- A fixed selected ruling yields the six original vertices. -/
theorem hexagon_of_selected_ruling {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬IsUnknot (range K.curve))
    (D : ContactRuling K a t) (sel : Selected K a t i) (good : GoodPlaneAnchor K a)
    (bend : rulingDet K D.tracking.endpoint a = 0 →
      rulingBend K D.tracking.endpoint a ≠ 0) : HasTrefoilHexagon K := by
  by_contra free
  obtain ⟨rank, unaligned⟩ := fixed_ruling_rank_three knotted free D sel good bend
  obtain ⟨F, C, B, P, hC, hB, order, inv, mixed, sector, sites, R, inside, box⟩ :=
    DirectAligned.classified_two_site_cube D sel rank free unaligned
  have c : P.diagram.site 0 = C := congrFun sites 0
  have b : P.diagram.site 1 = B := congrFun sites 1
  exact DirectAligned.inverted_cube_excluded F P sel (by rwa [c, b]) (by rwa [c, b])
    (by rwa [c, b]) (by simpa only [c, b] using! sector) inside box

/-- The exact formal preparation consumed by the local transition theorem.
The `ContactRuling` field includes full-line tracking, anchor independence,
finite hits, source fans, endpoint-tangency torsion, and finite contacts. -/
structure PreparedTransition (K : AnalyticKnot) (a t : ℝ) where
  transition : ShortcutTransition K a t
  anchor : a ∈ Ico (0 : ℝ) 1
  exposed : Exposed K a
  ruling : ContactRuling K a t
  goodPlane : GoodPlaneAnchor K a
  bend : rulingDet K ruling.tracking.endpoint a = 0 →
    rulingBend K ruling.tracking.endpoint a ≠ 0

/-- The Knot-Transition Proposition for the stated formal preparation. -/
theorem PreparedTransition.hexagon {K : AnalyticKnot} {a t : ℝ}
    (T : PreparedTransition K a t) (knotted : ¬IsUnknot (range K.curve)) :
    HasTrefoilHexagon K := by
  obtain ⟨i, sel⟩ := T.transition.selected (nonplanar_of_knotted K knotted)
    T.anchor T.exposed T.ruling.fans
  exact hexagon_of_selected_ruling knotted T.ruling sel T.goodPlane T.bend

/-- Existing analytic selection supplies the formal preparation. -/
theorem exists_prepared_transition (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) :
    ∃ a t : ℝ, Nonempty (PreparedTransition K a t) := by
  obtain ⟨a, t, i, D, sel, good, bend⟩ := selected_loss_with_bend K knotted
  obtain ⟨E, loss⟩ := sel.loss 1 one_pos
  have anchor : E.a = a := loss.anchor
  have aL : a < E.L := by simpa only [anchor] using E.times.1
  have Ra : E.R < a + 1 := by
    simpa only [anchor] using E.times.2.2.2.2.2
  exact ⟨a, t, ⟨{
    transition := ⟨E.L, E.R, ⟨aL, loss.bracket.2.1, loss.bracket.2.2.1, Ra⟩,
      loss.before, loss.after⟩
    anchor := sel.anchor
    exposed := sel.exposed
    ruling := D
    goodPlane := good
    bend := bend
  }⟩⟩

/-- The manuscript theorem assembled through the fixed-transition interface. -/
theorem prepared_main_claim : MainClaim := by
  intro K knotted
  obtain ⟨a, t, ⟨T⟩⟩ := exists_prepared_transition K knotted
  exact T.hexagon knotted

theorem prepared_circle_claim : Manuscript.CircleClaim :=
  Manuscript.mainClaim_iff_circleClaim.mp prepared_main_claim

theorem prepared_manuscript_claim : Manuscript.ManuscriptClaim :=
  Manuscript.mainClaim_iff_manuscriptClaim.mp prepared_main_claim

end

end Trefoil.OneHole.Extraction
