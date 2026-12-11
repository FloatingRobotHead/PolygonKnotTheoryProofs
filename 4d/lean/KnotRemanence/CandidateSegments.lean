module

public import KnotRemanence.GaussLocality

/-!
Fixed candidate-segment model of a deletion event. Segment geometry and projected
crossing order are fixed in each template. Deletion choices only activate segments.
The full diagram-locality hypotheses are proved for this model, not assumed.
Realizing this model from an actual polygon crossing is still a geometric obligation.
-/

@[expose] public section

namespace KnotRemanence

noncomputable section

variable {r : ℕ} {A E : Type*} [DecidableEq A]

def controlSupport : Option (Fin r) → Finset (Fin r)
  | none => ∅
  | some j => {j}

def segmentActive (control : Option (Fin r)) (required : Bool) (x : Cube r) : Bool :=
  match control with
  | none => true
  | some j => x j == required

theorem controlSupport_card (control : Option (Fin r)) : (controlSupport control).card ≤ 1 := by
  cases control <;> simp [controlSupport]

theorem segmentActive_local (control : Option (Fin r)) (required : Bool) :
    DependsOn (segmentActive control required) (controlSupport control) := by
  intro x y h
  cases control with
  | none => rfl
  | some j =>
    have hj := h j (by simp [controlSupport])
    simp [segmentActive, hj]

structure CandidatePool (r : ℕ) (E A : Type*) where
  control : E → Option (Fin r)
  required : E → Bool
  left : A → E
  right : A → E

def CandidatePool.support (pool : CandidatePool r E A) (a : A) : Finset (Fin r) :=
  controlSupport (pool.control (pool.left a)) ∪ controlSupport (pool.control (pool.right a))

def CandidatePool.active (pool : CandidatePool r E A) (a : A) (x : Cube r) : Bool :=
  segmentActive (pool.control (pool.left a)) (pool.required (pool.left a)) x &&
  segmentActive (pool.control (pool.right a)) (pool.required (pool.right a)) x

omit [DecidableEq A] in
theorem CandidatePool.support_card (pool : CandidatePool r E A) (a : A) :
    (pool.support a).card ≤ 2 := by
  have hl := controlSupport_card (pool.control (pool.left a))
  have hr := controlSupport_card (pool.control (pool.right a))
  have hu := Finset.card_union_le (controlSupport (pool.control (pool.left a)))
    (controlSupport (pool.control (pool.right a)))
  unfold CandidatePool.support
  omega

omit [DecidableEq A] in
theorem CandidatePool.active_local (pool : CandidatePool r E A) (a : A) :
    DependsOn (pool.active a) (pool.support a) := by
  intro x y h
  have hl := segmentActive_local (pool.control (pool.left a)) (pool.required (pool.left a)) x y
    (fun j hj => h j (Finset.mem_union.mpr (Or.inl hj)))
  have hr := segmentActive_local (pool.control (pool.right a)) (pool.required (pool.right a)) x y
    (fun j hj => h j (Finset.mem_union.mpr (Or.inr hj)))
  exact congrArg₂ (· && ·) hl hr

def candidateFamily (pool : CandidatePool r E A) (template : DiagramData A) :
    LocalDiagramFamily pool.support where
  diagram := fun x => {
    present := fun a => template.present a && pool.active a x
    sign := template.sign
    direction := template.direction
    before := template.before }
  present_local := by
    intro a x y h
    exact congrArg (fun z => template.present a && z) (pool.active_local a x y h)
  sign_local := fun _ _ _ _ => rfl
  direction_local := fun _ _ _ _ => rfl
  order_local := fun _ _ _ _ _ _ _ => rfl

/-- The marked crossing uses two retained segments, so has no deletion controls. -/
def candidateCrossing (pool : CandidatePool r E A) (marked : A)
    (hl : pool.control (pool.left marked) = none)
    (hr : pool.control (pool.right marked) = none)
    (plus minus : DiagramData A)
    (hp : ∀ a, plus.present a = minus.present a)
    (hs : ∀ a, a ≠ marked → plus.sign a = minus.sign a)
    (hd : ∀ a, a ≠ marked → plus.direction a = minus.direction a)
    (ho : ∀ a b e f, plus.before (a,e) (b,f) = minus.before (a,e) (b,f)) :
    DiagramCrossing r A where
  support := pool.support
  support_card := pool.support_card
  marked := marked
  marked_empty := by simp [CandidatePool.support, hl, hr, controlSupport]
  plus := candidateFamily pool plus
  minus := candidateFamily pool minus
  present_agree := by intro x a; simp [candidateFamily, hp a]
  sign_agree := fun _ a h => hs a h
  direction_agree := fun _ a h => hd a h
  order_agree := fun _ a b e f => ho a b e f

end

end KnotRemanence
