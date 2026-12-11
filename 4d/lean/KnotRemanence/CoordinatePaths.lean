module

public import KnotRemanence.AnchorSelection
public import Mathlib.Topology.Path

/-! Actual continuous paths obtained by concatenating single-coordinate moves.
Avoidance follows from the density premises of the anchor selection theorem;
the knot-specific proof of those premises is still required. -/

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def coordinateStepPath {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) :
    Path (corner left right j.val anchors) (corner left right (j.val + 1) anchors) where
  toFun t := coordinateStep left right j anchors t.val
  continuous_toFun := (coordinateStep_continuous left right j anchors).comp continuous_subtype_val
  source' := coordinateStep_start left right j anchors
  target' := coordinateStep_end left right j anchors

def staircasePathTo {m n : ℕ} (left right : Fin m) (anchors : (Fin m × Fin n) → ℝ) :
    (k : ℕ) → (hk : k ≤ n) → Path (corner left right 0 anchors) (corner left right k anchors)
  | 0, _ => Path.refl _
  | k + 1, hk =>
      (staircasePathTo left right anchors k (by omega)).trans
        (coordinateStepPath left right ⟨k, by omega⟩ anchors)

def staircasePath {m n : ℕ} (left right : Fin m) (anchors : (Fin m × Fin n) → ℝ) :
    Path (fun i => anchors (left, i)) (fun i => anchors (right, i)) :=
  (staircasePathTo left right anchors n le_rfl).cast
    (corner_zero left right anchors).symm (corner_end left right anchors).symm

/-- Any property holding initially and along each coordinate step holds on the
whole concatenated path. This applies to avoiding bad sets and staying in boxes. -/
theorem staircasePathTo_property {m n : ℕ} (left right : Fin m)
    (anchors : (Fin m × Fin n) → ℝ) (property : (Fin n → ℝ) → Prop)
    (hstart : property (corner left right 0 anchors))
    (hsteps : ∀ (j : Fin n) (t : ℝ), t ∈ Icc 0 1 → property (coordinateStep left right j anchors t))
    (k : ℕ) (hk : k ≤ n) :
    ∀ t, property (staircasePathTo left right anchors k hk t) := by
  induction k with
  | zero => intro t; exact hstart
  | succ k ih =>
    intro t
    have hr : staircasePathTo left right anchors (k + 1) hk t ∈
        range (staircasePathTo left right anchors k (by omega)) ∪
          range (coordinateStepPath left right ⟨k, by omega⟩ anchors) := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases hr with h | h
    · obtain ⟨s, hs⟩ := h
      rw [← hs]
      exact ih (by omega) s
    · obtain ⟨s, hs⟩ := h
      rw [← hs]
      exact hsteps ⟨k, by omega⟩ s.val s.property

theorem staircasePath_property {m n : ℕ} (left right : Fin m)
    (anchors : (Fin m × Fin n) → ℝ) (property : (Fin n → ℝ) → Prop)
    (hstart : property (fun i => anchors (left, i)))
    (hsteps : ∀ (j : Fin n) (t : ℝ), t ∈ Icc 0 1 → property (coordinateStep left right j anchors t)) :
    ∀ t, property (staircasePath left right anchors t) := by
  apply staircasePathTo_property left right anchors property
  · simpa [corner_zero] using hstart
  · exact hsteps

theorem staircasePath_stays_in_box {m n : ℕ} (left right : Fin m)
    (anchors : (Fin m × Fin n) → ℝ) (lo hi : Fin n → ℝ)
    (hL : InParameterBox lo hi (fun i => anchors (left, i)))
    (hR : InParameterBox lo hi (fun i => anchors (right, i))) :
    ∀ t, InParameterBox lo hi (staircasePath left right anchors t) :=
  staircasePath_property left right anchors _ hL
    (fun j t ht => coordinateStep_in_box left right j anchors lo hi hL hR t ht)

/-- The anchor choice produces genuine continuous paths avoiding B, with all
staircase corners off W. B ⊆ W also handles zero-dimensional constant paths. -/
theorem exists_avoiding_staircase_paths {E : Type*} [Fintype E] {m n : ℕ}
    (left right : E → Fin m) (W B : Set (Fin n → ℝ)) (hBW : B ⊆ W)
    (hW : IsClosed W) (hdW : Dense Wᶜ) (hdB : ∀ j, Dense (badStationary B j)ᶜ)
    (U : Set ((Fin m × Fin n) → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ W) ∧
      (∀ e t, staircasePath (left e) (right e) anchors t ∉ B) := by
  obtain ⟨anchors, haU, hcorners, hsteps⟩ :=
    exists_good_staircase_anchors left right W B hW hdW hdB U hU hne
  refine ⟨anchors, haU, hcorners, ?_⟩
  intro e
  apply staircasePath_property (left e) (right e) anchors (fun x => x ∉ B)
  · have hc := hcorners e 0
    rw [show (0 : Fin (n + 1)).val = 0 from rfl, corner_zero] at hc
    exact fun hb => hc (hBW hb)
  · exact fun j t _ => hsteps e j t

/-- Apply the original source curve to every coordinate of the constructed
parameter path. This is an actual continuous path of source-point tuples. -/
def sourceStaircasePath {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (γ : ℝ → X) (hγ : Continuous γ) (left right : Fin m)
    (anchors : (Fin m × Fin n) → ℝ) :
    Path (fun i => γ (anchors (left, i))) (fun i => γ (anchors (right, i))) :=
  (staircasePath left right anchors).map
    (continuous_pi (fun i => hγ.comp (continuous_apply i)))

theorem sourceStaircasePath_vertex {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (γ : ℝ → X) (hγ : Continuous γ) (left right : Fin m)
    (anchors : (Fin m × Fin n) → ℝ) (t : unitInterval) (i : Fin n) :
    sourceStaircasePath γ hγ left right anchors t i =
      γ (staircasePath left right anchors t i) := rfl

end
end KnotRemanence
