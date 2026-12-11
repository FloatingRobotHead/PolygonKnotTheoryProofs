import LabelTransport
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit
noncomputable section

structure Presents (X : Node) (p : PackedArrowPattern) where
  labels : Fin p.1 ≃ X.1.1.ActiveLabel
  mark : ∀ i, (X.1.1.mixed X.2).mark (labels i) = some (.arrow (p.2.direction i) (p.2.sign i))
  order : ∀ i j u v, (X.1.1.mixed X.2).before (labels i,u) (labels j,v) = p.2.before (i,u) (j,v)

def HasPattern (X : Node) (k : ArrowShape) : Prop :=
  ∃ p : PackedArrowPattern, (Quotient.mk arrowPatternSetoid p : ArrowShape) = k ∧ Nonempty (Presents X p)

theorem same_pattern {X Y : Node} {k : ArrowShape} (hx : HasPattern X k) (hy : HasPattern Y k) :
    cls X = cls Y := by
  obtain ⟨p,hp,⟨a⟩⟩ := hx
  obtain ⟨q,hq,⟨b⟩⟩ := hy
  obtain ⟨r : ArrowPatternIso p q⟩ := Quotient.exact (hp.trans hq.symm)
  let e := a.labels.symm.trans (r.rename.trans b.labels)
  apply Quotient.sound
  refine ⟨⟨e,?_,?_⟩⟩
  · intro i; obtain ⟨i,rfl⟩ := a.labels.surjective i
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,a.mark,b.mark,r.sign_eq,r.direction_eq]
  · intro i j u v
    obtain ⟨i,rfl⟩ := a.labels.surjective i
    obtain ⟨j,rfl⟩ := a.labels.surjective j
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,a.order,b.order,r.before_eq]

def flipBit {A : Type*} (B : DiagramData A) (a : A) : Bool := !B.before (a,false) (a,true)

/-- The relation between a polygon or long-curve Gauss code and an ordinary
positioned word. Each label is numbered once. All endpoint names are adjusted
to the project's convention that the false endpoint is encountered first. -/
structure Encodes {A : Type*} [Fintype A] [DecidableEq A] (X : Node) (B : DiagramData A) where
  label : A ↪ ℕ
  arrows : X.1.1.arrows = B.activeArrows.image label
  pure : X.1.1.chordLabels = ∅
  sign : ∀ a ∈ B.activeArrows, X.2 (label a) = B.sign a
  dir : ∀ a ∈ B.activeArrows, X.1.1.forward (label a) = Bool.xor (B.direction a) (flipBit B a)
  before : ∀ a ∈ B.activeArrows, ∀ b ∈ B.activeArrows, ∀ u v,
    decide (X.1.1.pos (label a,u) < X.1.1.pos (label b,v)) =
      B.before (a,Bool.xor u (flipBit B a)) (b,Bool.xor v (flipBit B b))

namespace Encodes
variable {A : Type*} [Fintype A] [DecidableEq A] {X : Node} {B : DiagramData A}
variable (h : Encodes X B)
include h

theorem kept_arrows (s : Finset A) (hs : s ⊆ B.activeArrows) :
    (keep X (s.image h.label)).1.1.arrows = s.image h.label := by
  exact inter_eq_right.mpr (h.arrows ▸ image_mono (f := ⇑h.label) hs)

theorem kept_has_pattern (s : Finset A) (hs : s ⊆ B.activeArrows) :
    HasPattern (keep X (s.image h.label)) (selectData B s).arrowShape := by
  let Y := keep X (s.image h.label)
  have ar := h.kept_arrows s hs
  have carrier : Y.1.1.arrows ∪ Y.1.1.chordLabels = s.image h.label := by rw [ar,show Y.1.1.chordLabels = ∅ from h.pure,union_empty]
  let E : s ≃ Y.1.1.ActiveLabel := Equiv.ofBijective
    (fun i => (⟨h.label i,carrier ▸ mem_image_of_mem _ i.property⟩ : Y.1.1.ActiveLabel))
    ⟨fun i j eq => Subtype.ext (h.label.injective (congrArg Subtype.val eq)),by
      intro j
      have jj := carrier.subset j.property
      obtain ⟨i,hi,eq⟩ := mem_image.mp jj
      exact ⟨⟨i,hi⟩,Subtype.ext eq⟩⟩
  let f : Fin s.card ≃ s := (Equiv.cast (by simp : Fin s.card = Fin (Fintype.card s))).trans (Fintype.equivFin s).symm
  refine Exists.intro ((selectData B s).numbered f) ⟨rfl,Nonempty.intro ?_⟩
  refine Presents.mk (X := Y) (f.trans E) ?_ ?_
  · intro i
    have mem : h.label (f i).val ∈ Y.1.1.arrows := ar ▸ mem_image_of_mem _ (f i).property
    change (if h.label (f i).val ∈ Y.1.1.arrows then some (GaussMark.arrow (X.1.1.forward _) (X.2 _))
      else some (.chord _)) = some (.arrow _ _)
    rw [if_pos mem]
    change some (GaussMark.arrow (X.1.1.forward (h.label (f i).val)) (X.2 (h.label (f i).val))) = _
    rw [h.dir _ (hs (f i).property),h.sign _ (hs (f i).property)]
    rfl
  · intro i j u v
    exact h.before _ (hs (f i).property) _ (hs (f j).property) u v

theorem kept_degree (s : Finset A) (hs : s ⊆ B.activeArrows) :
    (keep X (s.image h.label)).1.1.degree = s.card := by
  unfold degree
  rw [h.kept_arrows s hs,card_image_of_injective _ h.label.injective]
  change X.1.1.chordLabels.card + _ = _
  simp [h.pure]

end Encodes
end
end KnotRemanence.GPVPositionedWord.Weight
