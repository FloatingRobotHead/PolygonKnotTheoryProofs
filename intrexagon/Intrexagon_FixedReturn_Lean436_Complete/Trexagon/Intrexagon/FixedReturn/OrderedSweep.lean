import Intrexagon.FixedReturn.OrderedChords
import Trefoil.OrdinaryTransition
import Mathlib.Topology.Order.ProjIcc

/-!
# Selecting an ordinary loss in the ordered fixed-return family

The finite-prefix argument is performed on the concrete traces of
`OrderedChords`. Collision finiteness comes from anchored plane
transversality, and a zero-length cut is proved collision-free.

The last theorem explicitly requires regular local ambient motion of each
concrete stage and clearance of the fully inserted chords. Those geometric
inputs are not inferred from continuity of the family.
-/

namespace Trefoil.FixedReturn
open Set Filter OneHole.Extraction
open scoped Topology
noncomputable section

/-- The anchored noncollinearity condition itself excludes every interior
original return contact. This consequence uses no global `GoodCut`. -/
theorem AnchoredGoodCut.no_original_return_contact {K : AnalyticKnot} {a f : ℝ}
    (G : AnchoredGoodCut K a f) (order : a < f) (short : f < a + 1) :
    ¬contact K a f := by
  rintro ⟨t, ht, u, _, eq⟩
  exact G.third_point_off_secant (x := a) (y := f) (t := t) (Or.inl rfl)
    G.left_hit G.right_hit (curve_distinct_short K order short)
    (curve_distinct_short K ht.1 (ht.2.trans short))
    (curve_distinct_short K ht.2 (by linarith [ht.1])).symm u eq

/-- The opposite status orientation is obtained by reversing the parameter,
without moving the geometric return or changing the family traces. -/
theorem first_ordinary_gain {L R : ℝ} (LR : L < R) (f : ℝ → Set Space)
    {E : Set ℝ} (finite : E.Finite) (inside : E ⊆ Ioo L R)
    (move : ∀ b ∈ Icc L R, b ∉ E → ∀ᶠ s in 𝓝 b, AmbientIsotopic (f b) (f s))
    (no : ¬IsUnknot (f L)) (yes : IsUnknot (f R)) :
    ∃ b ∈ E, ∃ p q, L < p ∧ p < b ∧ b < q ∧ q < R ∧
      (∀ s ∈ Ioo p q, s ∈ E ↔ s = b) ∧
      (∀ s ∈ Ioo p b, ¬IsUnknot (f s)) ∧ (∀ s ∈ Ioo b q, IsUnknot (f s)) := by
  let reverseE := (fun x : ℝ => -x) '' E
  have membership (x : ℝ) : -x ∈ reverseE ↔ x ∈ E := by
    constructor
    · rintro ⟨s, hs, eq⟩
      have same : x = s := by linarith
      simpa only [same] using hs
    · intro hx; exact ⟨x, hx, rfl⟩
  have reversedInside : reverseE ⊆ Ioo (-R) (-L) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨neg_lt_neg (inside hs).2, neg_lt_neg (inside hs).1⟩
  have reversedMove (b : ℝ) (hb : b ∈ Icc (-R) (-L)) (regular : b ∉ reverseE) :
      ∀ᶠ s in 𝓝 b, AmbientIsotopic (f (-b)) (f (-s)) := by
    have inOriginal : -b ∈ Icc L R := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have noEvent : -b ∉ E := by
      intro event
      exact regular ⟨-b, event, neg_neg b⟩
    exact (continuous_neg.tendsto b).eventually (move (-b) inOriginal noEvent)
  obtain ⟨b, event, p, q, lp, pb, bq, qr, isolated, before, after⟩ :=
    first_ordinary_loss (neg_lt_neg LR) (fun s => f (-s)) (finite.image _)
      reversedInside reversedMove (by simpa only [neg_neg] using yes)
      (by simpa only [neg_neg] using no)
  have originalEvent : -b ∈ E := (membership (-b)).mp (by simpa only [neg_neg] using event)
  refine ⟨-b, originalEvent, -q, -p, by linarith, by linarith,
    by linarith, by linarith, ?_, ?_, ?_⟩
  · intro s hs
    calc
      s ∈ E ↔ -s ∈ reverseE := (membership s).symm
      _ ↔ -s = b := isolated (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      _ ↔ s = -b := by constructor <;> intro h <;> linarith
  · intro s hs
    simpa only [neg_neg] using after (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · intro s hs
    simpa only [neg_neg] using before (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Event selection for either orientation of the endpoint knot statuses. -/
theorem first_ordinary_change {L R : ℝ} (LR : L < R) (f : ℝ → Set Space)
    {E : Set ℝ} (finite : E.Finite) (inside : E ⊆ Ioo L R)
    (move : ∀ b ∈ Icc L R, b ∉ E → ∀ᶠ s in 𝓝 b, AmbientIsotopic (f b) (f s))
    (opposite : (IsUnknot (f L) ∧ ¬IsUnknot (f R)) ∨
      (¬IsUnknot (f L) ∧ IsUnknot (f R))) :
    ∃ b ∈ E, ∃ p q, L < p ∧ p < b ∧ b < q ∧ q < R ∧
      (∀ s ∈ Ioo p q, s ∈ E ↔ s = b) ∧
      (((∀ s ∈ Ioo p b, IsUnknot (f s)) ∧ (∀ s ∈ Ioo b q, ¬IsUnknot (f s))) ∨
       ((∀ s ∈ Ioo p b, ¬IsUnknot (f s)) ∧ (∀ s ∈ Ioo b q, IsUnknot (f s)))) := by
  rcases opposite with forward | backward
  · obtain ⟨b, event, p, q, lp, pb, bq, qr, isolated, before, after⟩ :=
      first_ordinary_loss LR f finite inside move forward.1 forward.2
    exact ⟨b, event, p, q, lp, pb, bq, qr, isolated, Or.inl ⟨before, after⟩⟩
  · obtain ⟨b, event, p, q, lp, pb, bq, qr, isolated, before, after⟩ :=
      first_ordinary_gain LR f finite inside move backward.1 backward.2
    exact ⟨b, event, p, q, lp, pb, bq, qr, isolated, Or.inr ⟨before, after⟩⟩

namespace OrderedWindows
variable {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)

/-- Extend a stage by holding its two endpoint traces constant outside the
source window. This is the extension used by the ordinary-loss theorem. -/
def clippedStageTrace (g : ℝ → Space) (i : Fin n) (d : ℝ) : Set Space :=
  W.stageTrace g i (projIcc (W.left i) (W.right i) (W.order i).2.1.le d)

theorem clippedStageTrace_eq (g : ℝ → Space) (i : Fin n) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i)) :
    W.clippedStageTrace g i d = W.stageTrace g i d := by
  simp only [clippedStageTrace, projIcc_of_mem _ hd]

/-- Relative-neighborhood motion on the closed source window supplies the
full-neighborhood hypothesis for its clipped extension. -/
theorem clipped_motion {g : ℝ → Space} (i : Fin n) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i))
    (move : ∀ᶠ s in 𝓝[Icc (W.left i) (W.right i)] d,
      AmbientIsotopic (W.stageTrace g i d) (W.stageTrace g i s)) :
    ∀ᶠ s in 𝓝 d,
      AmbientIsotopic (W.clippedStageTrace g i d) (W.clippedStageTrace g i s) := by
  let clip := projIcc (W.left i) (W.right i) (W.order i).2.1.le
  have cont : Continuous (fun s => (clip s : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have fix : (clip d : ℝ) = d := congrArg Subtype.val (projIcc_of_mem _ hd)
  have limit : Tendsto (fun s => (clip s : ℝ)) (𝓝 d)
      (𝓝[Icc (W.left i) (W.right i)] d) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun s => (clip s : ℝ))
    · simpa only [fix] using (cont.continuousAt (x := d)).tendsto
    · exact Filter.Eventually.of_forall fun s => (clip s).property
  rw [W.clippedStageTrace_eq g i hd]
  exact limit.eventually move

/-- A difference between the initial and final prefix forces an actual
change between two consecutive prefixes. This applies to any predicate. -/
theorem exists_changing_stage (g : ℝ → Space) (P : Set Space → Prop)
    (start : P (W.prefixTrace g 0)) (finish : ¬P (W.prefixTrace g n)) :
    ∃ i : Fin n, P (W.stageTrace g i (W.left i)) ∧
      ¬P (W.stageTrace g i (W.right i)) := by
  classical
  by_contra none
  have step (i : Fin n) (yes : P (W.prefixTrace g i.val)) :
      P (W.prefixTrace g (i.val + 1)) := by
    by_contra no
    exact none ⟨i, by simpa only [stageTrace_left] using yes,
      by simpa only [stageTrace_right] using no⟩
  have all (k : ℕ) (hk : k ≤ n) : P (W.prefixTrace g k) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      exact step ⟨k, by omega⟩ (ih (by omega))
  exact finish (all n le_rfl)

/-- At the start of a stage the active chord is the single original point C.
Anchored general position excludes C from the fixed return AF. -/
theorem no_collision_at_left (K : AnalyticKnot) (i : Fin n)
    (G : AnchoredGoodCut K a f) (short : f < a + 1) :
    ¬ChordReturnCollision K a (W.left i) f (W.left i) := by
  rintro ⟨u, _, v, _, eq⟩
  have ac := (W.order i).1
  have cf := (W.order i).2.1.trans (W.order i).2.2
  have af := ac.trans cf
  have off := G.third_point_off_secant (x := a) (y := f) (t := W.left i)
    (Or.inl rfl) G.left_hit G.right_hit
    (curve_distinct_short K af short)
    (curve_distinct_short K ac (cf.trans short))
    (curve_distinct_short K cf (by linarith)).symm v
  apply off
  simpa only [edge, ← add_smul, sub_add_cancel, one_smul] using eq

/-- When the completed active chord is clear, all collision times of its
stage lie strictly inside the source window. -/
theorem stageEvents_inside (K : AnalyticKnot) (i : Fin n)
    (G : AnchoredGoodCut K a f) (short : f < a + 1)
    (finished : ¬ChordReturnCollision K a (W.left i) f (W.right i)) :
    W.stageEvents K i ⊆ Ioo (W.left i) (W.right i) := by
  rintro d ⟨hd, hit⟩
  have left : d ≠ W.left i := fun eq => W.no_collision_at_left K i G short (eq ▸ hit)
  have right : d ≠ W.right i := fun eq => finished (eq ▸ hit)
  exact ⟨lt_of_le_of_ne hd.1 left.symm, lt_of_le_of_ne hd.2 right⟩

/-- A selected collision is an ordered cut of the original analytic curve,
not a cut of a later polygonal replacement. -/
theorem event_originalArcCut (K : AnalyticKnot) (i : Fin n)
    (G : AnchoredGoodCut K a f) (atLeft : G.normal (K.curve (W.left i)) = G.level)
    (short : f < a + 1) {d : ℝ} (event : d ∈ W.stageEvents K i) :
    OriginalArcCut K a (W.left i) d f G := by
  have left : d ≠ W.left i := fun eq => W.no_collision_at_left K i G short (eq ▸ event.2)
  exact event.2.originalArcCut atLeft
    ⟨(W.order i).1, lt_of_le_of_ne event.1.1 left.symm,
      event.1.2.trans_lt (W.order i).2.2, short⟩

/-- Finite-stage selection followed by ordinary-event selection for the
same fixed AF return. The regular-motion hypothesis refers to the actual
ordered stage, and the result retains the actual original source ordering. -/
theorem exists_ordinary_loss (K : AnalyticKnot) (short : f < a + 1)
    (planes : ∀ i : Fin n, AnchoredGoodCut K a f)
    (hits : ∀ i, (planes i).normal (K.curve (W.left i)) = (planes i).level)
    (finished : ∀ i, ¬ChordReturnCollision K a (W.left i) f (W.right i))
    (move : ∀ i : Fin n, ∀ d ∈ Icc (W.left i) (W.right i),
      d ∉ W.stageEvents K i →
      ∀ᶠ s in 𝓝[Icc (W.left i) (W.right i)] d,
        AmbientIsotopic (W.stageTrace K.curve i d) (W.stageTrace K.curve i s))
    (start : IsUnknot (W.prefixTrace K.curve 0))
    (finish : ¬IsUnknot (W.prefixTrace K.curve n)) :
    ∃ (i : Fin n) (d : ℝ), d ∈ W.stageEvents K i ∧
      OriginalArcCut K a (W.left i) d f (planes i) ∧
      ∃ p q, W.left i < p ∧ p < d ∧ d < q ∧ q < W.right i ∧
        (∀ s ∈ Ioo p q, s ∈ W.stageEvents K i ↔ s = d) ∧
        (∀ s ∈ Ioo p d, IsUnknot (W.stageTrace K.curve i s)) ∧
        (∀ s ∈ Ioo d q, ¬IsUnknot (W.stageTrace K.curve i s)) := by
  obtain ⟨i, yes, no⟩ := W.exists_changing_stage K.curve IsUnknot start finish
  have leftEq := W.clippedStageTrace_eq K.curve i (left_mem_Icc.mpr (W.order i).2.1.le)
  have rightEq := W.clippedStageTrace_eq K.curve i (right_mem_Icc.mpr (W.order i).2.1.le)
  obtain ⟨d, event, p, q, lp, pd, dq, qr, isolated, before, after⟩ :=
    first_ordinary_loss (W.order i).2.1 (W.clippedStageTrace K.curve i)
      (W.finite_stageEvents K i (planes i) (hits i))
      (W.stageEvents_inside K i (planes i) short (finished i))
      (fun s hs reg => W.clipped_motion i hs (move i s hs reg))
      (by simpa only [leftEq] using yes) (by simpa only [rightEq] using no)
  exact ⟨i, d, event, W.event_originalArcCut K i (planes i) (hits i) short event,
    p, q, lp, pd, dq, qr, isolated,
    fun s hs => by
      simpa only [W.clippedStageTrace_eq K.curve i
        ⟨(lp.trans hs.1).le, (hs.2.trans (dq.trans qr)).le⟩] using before s hs,
    fun s hs => by
      simpa only [W.clippedStageTrace_eq K.curve i
        ⟨((lp.trans pd).trans hs.1).le, (hs.2.trans qr).le⟩] using after s hs⟩

/-- The original and fully edited shortcuts may have opposite statuses in
either orientation. In both cases an ordered stage has an isolated ordinary
crossing with constant opposite statuses on its two sides. -/
theorem exists_ordinary_change (K : AnalyticKnot) (short : f < a + 1)
    (planes : ∀ i : Fin n, AnchoredGoodCut K a f)
    (hits : ∀ i, (planes i).normal (K.curve (W.left i)) = (planes i).level)
    (finished : ∀ i, ¬ChordReturnCollision K a (W.left i) f (W.right i))
    (move : ∀ i : Fin n, ∀ d ∈ Icc (W.left i) (W.right i),
      d ∉ W.stageEvents K i →
      ∀ᶠ s in 𝓝[Icc (W.left i) (W.right i)] d,
        AmbientIsotopic (W.stageTrace K.curve i d) (W.stageTrace K.curve i s))
    (opposite : (IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
      (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) :
    ∃ (i : Fin n) (d : ℝ), d ∈ W.stageEvents K i ∧
      OriginalArcCut K a (W.left i) d f (planes i) ∧
      ∃ p q, W.left i < p ∧ p < d ∧ d < q ∧ q < W.right i ∧
        (∀ s ∈ Ioo p q, s ∈ W.stageEvents K i ↔ s = d) ∧
        (((∀ s ∈ Ioo p d, IsUnknot (W.stageTrace K.curve i s)) ∧
          (∀ s ∈ Ioo d q, ¬IsUnknot (W.stageTrace K.curve i s))) ∨
         ((∀ s ∈ Ioo p d, ¬IsUnknot (W.stageTrace K.curve i s)) ∧
          (∀ s ∈ Ioo d q, IsUnknot (W.stageTrace K.curve i s)))) := by
  classical
  have changing : ∃ i : Fin n,
      (IsUnknot (W.stageTrace K.curve i (W.left i)) ∧
        ¬IsUnknot (W.stageTrace K.curve i (W.right i))) ∨
      (¬IsUnknot (W.stageTrace K.curve i (W.left i)) ∧
        IsUnknot (W.stageTrace K.curve i (W.right i))) := by
    rcases opposite with forward | backward
    · obtain ⟨i, h⟩ := W.exists_changing_stage K.curve IsUnknot forward.1 forward.2
      exact ⟨i, Or.inl h⟩
    · obtain ⟨i, h⟩ := W.exists_changing_stage K.curve (fun S => ¬IsUnknot S)
        backward.1 (not_not.mpr backward.2)
      exact ⟨i, Or.inr ⟨h.1, not_not.mp h.2⟩⟩
  obtain ⟨i, changing⟩ := changing
  have leftEq := W.clippedStageTrace_eq K.curve i (left_mem_Icc.mpr (W.order i).2.1.le)
  have rightEq := W.clippedStageTrace_eq K.curve i (right_mem_Icc.mpr (W.order i).2.1.le)
  obtain ⟨d, event, p, q, lp, pd, dq, qr, isolated, statuses⟩ :=
    first_ordinary_change (W.order i).2.1 (W.clippedStageTrace K.curve i)
      (W.finite_stageEvents K i (planes i) (hits i))
      (W.stageEvents_inside K i (planes i) short (finished i))
      (fun s hs reg => W.clipped_motion i hs (move i s hs reg))
      (by simpa only [leftEq, rightEq] using changing)
  have beforeEq (s : ℝ) (hs : s ∈ Ioo p d) :=
    W.clippedStageTrace_eq K.curve i ⟨(lp.trans hs.1).le, (hs.2.trans (dq.trans qr)).le⟩
  have afterEq (s : ℝ) (hs : s ∈ Ioo d q) :=
    W.clippedStageTrace_eq K.curve i ⟨((lp.trans pd).trans hs.1).le, (hs.2.trans qr).le⟩
  refine ⟨i, d, event, W.event_originalArcCut K i (planes i) (hits i) short event,
    p, q, lp, pd, dq, qr, isolated, ?_⟩
  rcases statuses with forward | backward
  · exact Or.inl ⟨fun s hs => by simpa only [beforeEq s hs] using forward.1 s hs,
      fun s hs => by simpa only [afterEq s hs] using forward.2 s hs⟩
  · exact Or.inr ⟨fun s hs => by simpa only [beforeEq s hs] using backward.1 s hs,
      fun s hs => by simpa only [afterEq s hs] using backward.2 s hs⟩

end OrderedWindows
end
end Trefoil.FixedReturn
