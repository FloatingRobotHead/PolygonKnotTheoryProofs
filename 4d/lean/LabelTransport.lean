import WeightRecursion
import Mathlib.Logic.Equiv.Fintype
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit FreshPackets
noncomputable section

/-- Transport only information intrinsic to a based signed drawing. Numerical
positions and the signs of unused labels may vary freely. -/
structure Rel (W V : GPVPositionedWord) (sg tg : ℕ → Bool) (r : Equiv.Perm ℕ) : Prop where
  arr : ∀ i, i ∈ W.arrows ↔ r i ∈ V.arrows
  ch : ∀ i, i ∈ W.chordLabels ↔ r i ∈ V.chordLabels
  dir : ∀ i ∈ W.arrows, W.forward i = V.forward (r i)
  sign : ∀ i, W.Active i → sg i = tg (r i)
  lt : ∀ i, W.Active i → ∀ j, W.Active j → ∀ e f,
    W.pos (i,e) < W.pos (j,f) ↔ V.pos (r i,e) < V.pos (r j,f)

namespace Rel
variable {W V : GPVPositionedWord} {sg tg : ℕ → Bool} {r : Equiv.Perm ℕ}
variable (h : Rel W V sg tg r)
include h

theorem active (i : ℕ) : W.Active i ↔ V.Active (r i) := or_congr (h.arr i) (h.ch i)

def iso (h : Rel W V sg tg r) : Iso (W,sg) (V,tg) := by
  let e : W.ActiveLabel ≃ V.ActiveLabel := r.subtypeEquiv
    (fun i => by simpa only [mem_union,Active] using h.active i)
  refine ⟨e,?_,?_⟩
  · intro i
    have act := mem_union.mp i.property
    change (if i.val ∈ W.arrows then some (GaussMark.arrow (W.forward i) (sg i)) else some (GaussMark.chord (sg i))) =
      (if r i.val ∈ V.arrows then some (GaussMark.arrow (V.forward (r i)) (tg (r i))) else some (GaussMark.chord (tg (r i))))
    by_cases ha : i.val ∈ W.arrows
    · simp [ha,(h.arr _).mp ha,h.dir _ ha,h.sign _ act]
    · simp [ha,mt (h.arr _).mpr ha,h.sign _ act]
  · intro i j e f
    apply decide_eq_decide.mpr
    exact h.lt _ (mem_union.mp i.property) _ (mem_union.mp j.property) e f

omit h in
theorem of_iso (ho : W.Ordered) (hv : V.Ordered) (e : Iso (W,sg) (V,tg)) :
    ∃ r : Equiv.Perm ℕ, Rel W V sg tg r := by
  classical
  let r := e.labels.extendSubtype
  have eq (i : W.ActiveLabel) : r i = (e.labels i).val := e.labels.extendSubtype_apply_of_mem i i.property
  have ac (i : ℕ) : W.Active i ↔ V.Active (r i) := by
    simp only [Active,← mem_union]
    constructor
    · exact e.labels.extendSubtype_mem i
    · intro hh; by_contra hn; exact e.labels.extendSubtype_not_mem i hn hh
  have arrow (i : W.ActiveLabel) : i.val ∈ W.arrows ↔ (e.labels i).val ∈ V.arrows := by
    rw [← W.mixed_mem_arrows sg,← V.mixed_mem_arrows tg]
    simp only [MixedGauss.mem_arrows,e.mark]
  have chord (i : W.ActiveLabel) : i.val ∈ W.chordLabels ↔ (e.labels i).val ∈ V.chordLabels := by
    rw [← W.mixed_mem_chords ho sg,← V.mixed_mem_chords hv tg]
    simp only [MixedGauss.mem_chords,e.mark]
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · intro a
    by_cases ha : W.Active a
    · let i : W.ActiveLabel := ⟨a,mem_union.mpr ha⟩
      exact (eq i) ▸ arrow i
    · exact iff_of_false (fun q => ha (Or.inl q)) (fun q => ha ((ac a).mpr (Or.inl q)))
  · intro a
    by_cases ha : W.Active a
    · let i : W.ActiveLabel := ⟨a,mem_union.mpr ha⟩
      exact (eq i) ▸ chord i
    · exact iff_of_false (fun q => ha (Or.inr q)) (fun q => ha ((ac a).mpr (Or.inr q)))
  · intro a ha
    let i : W.ActiveLabel := ⟨a,mem_union_left _ ha⟩
    have hm := e.mark i
    have hv' := (arrow i).mp ha
    simp only [mixed,show i.val ∈ W.arrows from ha,hv',ite_true,Option.some.injEq,GaussMark.arrow.injEq] at hm
    exact (eq i) ▸ hm.1
  · intro a ha
    let i : W.ActiveLabel := ⟨a,mem_union.mpr ha⟩
    have hm := e.mark i
    by_cases harr : a ∈ W.arrows
    · have hv' := (arrow i).mp harr
      simp only [mixed,show i.val ∈ W.arrows from harr,hv',ite_true,Option.some.injEq,GaussMark.arrow.injEq] at hm
      exact (eq i) ▸ hm.2
    · have hv' := mt (arrow i).mpr harr
      simp only [mixed,show i.val ∉ W.arrows from harr,hv',ite_false,Option.some.injEq,GaussMark.chord.injEq] at hm
      exact (eq i) ▸ hm
  · intro a ha b hb u v
    let i : W.ActiveLabel := ⟨a,mem_union.mpr ha⟩
    let j : W.ActiveLabel := ⟨b,mem_union.mpr hb⟩
    have hh := decide_eq_decide.mp (e.before i j u v)
    simpa only [← eq i,← eq j] using hh

theorem symm : Rel V W tg sg r.symm := by
  refine ⟨fun i => ?_,fun i => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi j hj a b => ?_⟩
  · simpa using (h.arr (r.symm i)).symm
  · simpa using (h.ch (r.symm i)).symm
  · symm; simpa using h.dir (r.symm i) ((h.arr _).mpr (by simpa))
  · symm; simpa using h.sign (r.symm i) ((h.active _).mpr (by simpa))
  · simpa using (h.lt (r.symm i) ((h.active _).mpr (by simpa)) (r.symm j)
      ((h.active _).mpr (by simpa)) a b).symm

theorem germ_eq {a c : ℕ} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels) (e : Bool) :
    germ W sg a c e = germ V tg (r a) (r c) e := by
  have o : (fun i j => decide (W.pos (a,i) < W.pos (c,j))) =
      (fun i j => decide (V.pos (r a,i) < V.pos (r c,j))) :=
    funext (fun i => funext (fun j => decide_eq_decide.mpr (h.lt a (.inl ha) c (.inr hc) i j)))
  simp only [germ,h.sign _ (Or.inl ha),h.sign _ (Or.inr hc),h.dir _ ha,o]

/-- Every bad position is anchored at the first visit to a label; transport
the anchor and the preceding-chord test without using numerical positions. -/
theorem bad_image {n : ℕ} (hn : W.BadPosition n) :
    ∃ i, W.Active i ∧ n = W.pos (i,false) ∧ V.BadPosition (V.pos (r i,false)) := by
  rcases hn with ⟨i,hi,back,rfl⟩ | ⟨i,hi,rfl,a,ha,e,he,none⟩
  · exact ⟨i,.inl hi,rfl,Or.inl ⟨r i,(h.arr i).mp hi,(h.dir i hi).symm.trans back,rfl⟩⟩
  · refine ⟨i,.inr hi,rfl,Or.inr ⟨r i,(h.ch i).mp hi,rfl,r a,(h.arr a).mp ha,e,
      (h.lt a (.inl ha) i (.inr hi) e false).mp he,?_⟩⟩
    intro q hq between
    obtain ⟨⟨j,b⟩,hj,rfl⟩ := mem_image.mp hq
    obtain ⟨j,rfl⟩ := r.surjective j
    have hc := (h.ch j).mpr (mem_product.mp hj).1
    exact none _ (W.chordPosition_mem hc b) ⟨(h.lt a (.inl ha) j (.inr hc) e b).mpr between.1,
      (h.lt j (.inr hc) i (.inr hi) b false).mpr between.2⟩

theorem terminal : W.Terminal ↔ V.Terminal :=
  ⟨fun hw n hn => by obtain ⟨i,_,_,hi⟩ := h.symm.bad_image hn; exact hw _ hi,
   fun hv n hn => by obtain ⟨i,_,_,hi⟩ := h.bad_image hn; exact hv _ hi⟩

theorem first {i : ℕ} (hi : W.Active i) (hf : ∀ n, W.BadPosition n → W.pos (i,false) ≤ n) :
    ∀ n, V.BadPosition n → V.pos (r i,false) ≤ n := by
  intro n hn
  obtain ⟨a,ha,eq,hbad⟩ := h.symm.bad_image hn
  have o := h.lt (r.symm a) ((h.symm.active _).mp ha) i hi false false
  rw [eq]
  apply le_of_not_gt
  simpa using (not_lt.mpr (hf _ hbad) ∘ o.mpr : ¬ V.pos (r (r.symm a),false) < V.pos (r i,false))

def move (m : FirstMove W) : FirstMove V := by
  cases m with
  | arrow a ha back hf => exact .arrow (r a) ((h.arr a).mp ha) ((h.dir a ha).symm.trans back) (h.first (.inl ha) hf)
  | chord a c e ha hc hb hi hf =>
    refine .chord (r a) (r c) e ((h.arr a).mp ha) ((h.ch c).mp hc)
      ((h.lt a (.inl ha) c (.inr hc) e false).mp hb) ?_ (h.first (.inr hc) hf)
    intro j hj f hh
    obtain ⟨k,rfl⟩ := r.surjective j
    have hk := (h.active k).mpr hj
    exact hi k hk f ⟨(h.lt a (.inl ha) k hk e f).mpr hh.1,(h.lt k hk c (.inr hc) f false).mpr hh.2⟩

theorem keep_image (s : Finset ℕ) :
    Rel (W.keepArrows s) (V.keepArrows (s.image r)) sg tg r := by
  have inc (i) (hi : (W.keepArrows s).Active i) : W.Active i := hi.imp (fun h => (mem_inter.mp h).1) id
  exact ⟨fun i => by simp [keepArrows,h.arr i],h.ch,fun _ hi => h.dir _ (mem_inter.mp hi).1,
    fun i hi => h.sign _ (inc i hi),fun i hi j hj => h.lt _ (inc i hi) _ (inc j hj)⟩

theorem bare_eq : (Quotient.mk diagramSetoid (W.keepArrows ∅,sg) : SignedDiagram) =
    Quotient.mk diagramSetoid (V.keepArrows ∅,tg) := by
  apply Quotient.sound
  change Nonempty (Iso (W.keepArrows ∅,sg) (V.keepArrows ∅,tg))
  simpa using (show Nonempty (Iso ((W.keepArrows ∅),sg) ((V.keepArrows (image r ∅)),tg)) from ⟨(h.keep_image ∅).iso⟩)
end Rel
end
end KnotRemanence.GPVPositionedWord.Weight
