module

public import KnotRemanence.GPVReduction
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace KnotRemanence

open Finset
noncomputable section

/-- Numbered arrow patterns on a line. The two ends of each arrow are named
by their order along the line. Invalid boolean matrices may be given arbitrary
weights. Validity for the patterns realized by a projection is a separate theorem. -/
structure NumberedArrowPattern (n : ℕ) where
  sign : Fin n → Bool
  direction : Fin n → Bool
  before : (Fin n × Bool) → (Fin n × Bool) → Bool

abbrev PackedArrowPattern := Σ n, NumberedArrowPattern n

structure ArrowPatternIso (x y : PackedArrowPattern) where
  rename : Fin x.1 ≃ Fin y.1
  sign_eq : ∀ i, x.2.sign i = y.2.sign (rename i)
  direction_eq : ∀ i, x.2.direction i = y.2.direction (rename i)
  before_eq : ∀ i j e f, x.2.before (i,e) (j,f) = y.2.before (rename i,e) (rename j,f)

def ArrowPatternIso.refl (x : PackedArrowPattern) : ArrowPatternIso x x :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl⟩

def ArrowPatternIso.symm {x y : PackedArrowPattern} (h : ArrowPatternIso x y) :
    ArrowPatternIso y x where
  rename := h.rename.symm
  sign_eq i := by simpa using (h.sign_eq (h.rename.symm i)).symm
  direction_eq i := by simpa using (h.direction_eq (h.rename.symm i)).symm
  before_eq i j e f := by simpa using (h.before_eq (h.rename.symm i) (h.rename.symm j) e f).symm

def ArrowPatternIso.trans {x y z : PackedArrowPattern} (h : ArrowPatternIso x y)
    (k : ArrowPatternIso y z) : ArrowPatternIso x z where
  rename := h.rename.trans k.rename
  sign_eq i := (h.sign_eq i).trans (k.sign_eq _)
  direction_eq i := (h.direction_eq i).trans (k.direction_eq _)
  before_eq i j e f := (h.before_eq i j e f).trans (k.before_eq _ _ e f)

def arrowPatternSetoid : Setoid PackedArrowPattern where
  r x y := Nonempty (ArrowPatternIso x y)
  iseqv := ⟨fun x => ⟨ArrowPatternIso.refl x⟩,
    fun ⟨h⟩ => ⟨h.symm⟩,fun ⟨h⟩ ⟨k⟩ => ⟨h.trans k⟩⟩

abbrev ArrowShape := Quotient arrowPatternSetoid

def arrowShapeSize (x : ArrowShape) : ℕ :=
  Quotient.lift (s := arrowPatternSetoid) (fun p : PackedArrowPattern => p.1) (by
    intro p q hpq
    change Nonempty (ArrowPatternIso p q) at hpq
    obtain ⟨h⟩ := hpq
    simpa using Fintype.card_congr h.rename) x

variable {A B G : Type*} [AddCommGroup G]

/-- Normalize endpoint names so that false always denotes the earlier end.
The direction bit reverses precisely when the endpoint names are swapped. -/
def SelectedData.earlyBit {s : Finset A} (x : SelectedData s) (i : s) : Bool :=
  !x.before (i,false) (i,true)

abbrev SelectedData.numbered {s : Finset A} (x : SelectedData s)
    (e : Fin s.card ≃ s) : PackedArrowPattern :=
  ⟨s.card, {
    sign := fun i => x.sign (e i)
    direction := fun i => Bool.xor (x.direction (e i)) (x.earlyBit (e i))
    before := fun i j => x.before (e i.1,Bool.xor i.2 (x.earlyBit (e i.1)))
      (e j.1,Bool.xor j.2 (x.earlyBit (e j.1))) }⟩

def SelectedData.arrowShape {s : Finset A} (x : SelectedData s) : ArrowShape :=
  Quotient.mk _ (x.numbered ((Equiv.cast (by simp : Fin s.card = Fin (Fintype.card s))).trans
    (Fintype.equivFin s).symm))

theorem SelectedData.arrowShape_size {s : Finset A} (x : SelectedData s) :
    arrowShapeSize x.arrowShape = s.card := rfl

theorem SelectedData.arrowShape_numbering_independent {s : Finset A} (x : SelectedData s)
    (e f : Fin s.card ≃ s) :
    (Quotient.mk arrowPatternSetoid (x.numbered e) : ArrowShape) =
      Quotient.mk arrowPatternSetoid (x.numbered f) := by
  apply Quotient.sound
  have h (i : Fin s.card) : f ((e.trans f.symm) i) = e i :=
    f.apply_symm_apply (e i)
  refine ⟨⟨e.trans f.symm,?_,?_,?_⟩⟩
  · intro i
    change x.sign (e i) = x.sign (f ((e.trans f.symm) i))
    rw [h]
  · intro i
    change Bool.xor (x.direction (e i)) (x.earlyBit (e i)) =
      Bool.xor _ _
    exact congrArg (fun j => Bool.xor (x.direction j) (x.earlyBit j)) (h i).symm
  · intro i j p q
    change x.before (e i,Bool.xor p (x.earlyBit (e i))) (e j,Bool.xor q (x.earlyBit (e j))) =
      x.before (f ((e.trans f.symm) i),Bool.xor p (x.earlyBit (f ((e.trans f.symm) i))))
        (f ((e.trans f.symm) j),Bool.xor q (x.earlyBit (f ((e.trans f.symm) j))))
    rw [h,h]

theorem SelectedData.arrowShape_relabel {s : Finset A} {t : Finset B}
    (x : SelectedData s) (y : SelectedData t) (e : s ≃ t)
    (hs : ∀ a, x.sign a = y.sign (e a))
    (hd : ∀ a, x.direction a = y.direction (e a))
    (hb : ∀ a b p q, x.before (a,p) (b,q) = y.before (e a,p) (e b,q)) :
    x.arrowShape = y.arrowShape := by
  let ls : Fin s.card ≃ s := (Equiv.cast (by simp)).trans (Fintype.equivFin s).symm
  let lt : Fin t.card ≃ t := (Equiv.cast (by simp)).trans (Fintype.equivFin t).symm
  change (Quotient.mk arrowPatternSetoid (x.numbered ls) : ArrowShape) =
    Quotient.mk arrowPatternSetoid (y.numbered lt)
  apply Quotient.sound
  have he (i : s) : x.earlyBit i = y.earlyBit (e i) := by
    simp only [SelectedData.earlyBit,hb]
  let E := ls.trans (e.trans lt.symm)
  have hE (i : Fin s.card) : lt (E i) = e (ls i) := lt.apply_symm_apply (e (ls i))
  refine ⟨⟨E,?_,?_,?_⟩⟩
  · intro i
    change x.sign (ls i) = y.sign (lt (E i))
    rw [hE]
    exact hs _
  · intro i
    change Bool.xor (x.direction (ls i)) (x.earlyBit (ls i)) =
      Bool.xor (y.direction (lt (E i))) (y.earlyBit (lt (E i)))
    rw [hE,hd,he]
  · intro i j p q
    change x.before (ls i,Bool.xor p (x.earlyBit (ls i))) (ls j,Bool.xor q (x.earlyBit (ls j))) =
      y.before (lt (E i),Bool.xor p (y.earlyBit (lt (E i))))
        (lt (E j),Bool.xor q (y.earlyBit (lt (E j))))
    rw [hE,hE,he,he,hb]

variable [DecidableEq A] [Fintype A]

def DiagramData.activeArrows (D : DiagramData A) : Finset A :=
  Finset.univ.filter (fun a => D.present a = true)

theorem DiagramData.subset_activeArrows (D : DiagramData A) (s : Finset A) :
    s ⊆ D.activeArrows ↔ ∀ a ∈ s, D.present a = true := by
  simp [DiagramData.activeArrows,Finset.subset_iff]

/-- One list of selections works for all diagrams drawn from the same finite
candidate crossing set. Each set appears exactly once. -/
def boundedSelections (A : Type*) [DecidableEq A] [Fintype A] (d : ℕ) : List (Finset A) :=
  ((Finset.univ : Finset A).powerset.filter (fun s => s.card ≤ d)).toList

theorem mem_boundedSelections {d : ℕ} {s : Finset A} :
    s ∈ boundedSelections A d ↔ s.card ≤ d := by
  simp [boundedSelections]

theorem gaussValue_eq_active_sum (w : ∀ s : Finset A, SelectedData s → G)
    (D : DiagramData A) (d : ℕ) :
    gaussValue w (boundedSelections A d) D =
      ∑ s ∈ D.activeArrows.powerset.filter (fun s => s.card ≤ d), w s (selectData D s) := by
  classical
  have hsum (u : Finset (Finset A)) (g : Finset A → G) : (u.toList.map g).sum = ∑ s ∈ u, g s := by
    change (u.val.toList.map g).sum = _
    rw [Multiset.sum_map_toList]
    rfl
  rw [gaussValue,boundedSelections,hsum]
  have he : D.activeArrows.powerset.filter (fun s => s.card ≤ d) =
      ((Finset.univ : Finset A).powerset.filter (fun s => s.card ≤ d)).filter
        (fun s => s ⊆ D.activeArrows) := by
    ext s
    simp [and_comm]
  rw [he]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  simp only [diagramTerm,D.subset_activeArrows]
  split_ifs <;> rfl

/-- Plug a global shape coefficient into the deletion-local formula. -/
theorem gaussValue_shape_formula (w : ArrowShape → G) (D : DiagramData A) (d : ℕ) :
    gaussValue (fun _ x => w x.arrowShape) (boundedSelections A d) D =
      ∑ s ∈ D.activeArrows.powerset.filter (fun s => s.card ≤ d),
        w (selectData D s).arrowShape :=
  gaussValue_eq_active_sum _ D d

theorem shape_formula_jump_cancels {r d : ℕ} (C : DiagramCrossing r A)
    (w : ArrowShape → G) (hr : 2*d-2 < r) :
    altSum r (fun x =>
      (∑ s ∈ (C.plus.diagram x).activeArrows.powerset.filter (fun s => s.card ≤ d),
        w (selectData (C.plus.diagram x) s).arrowShape) -
      (∑ s ∈ (C.minus.diagram x).activeArrows.powerset.filter (fun s => s.card ≤ d),
        w (selectData (C.minus.diagram x) s).arrowShape)) = 0 := by
  simp_rw [← gaussValue_shape_formula]
  exact gauss_jump_cancels C _ (boundedSelections A d) (fun _ h => mem_boundedSelections.mp h) hr

end
end KnotRemanence
