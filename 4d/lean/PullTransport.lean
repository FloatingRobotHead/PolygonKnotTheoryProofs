import LabelTransport
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit FreshPackets
noncomputable section

namespace Rel
variable {W V : GPVPositionedWord} {sg tg : ℕ → Bool} {r : Equiv.Perm ℕ}
variable (h : Rel W V sg tg r)
include h

theorem arr_image : W.arrows.image r = V.arrows := by
  ext j; obtain ⟨i,rfl⟩ := r.surjective j; simpa using h.arr i
theorem ch_image : W.chordLabels.image r = V.chordLabels := by
  ext j; obtain ⟨i,rfl⟩ := r.surjective j; simpa using h.ch i

theorem agree {q : Equiv.Perm ℕ} (eq : ∀ i, W.Active i → r i = q i) : Rel W V sg tg q := by
  have ar : W.arrows.image q = V.arrows := (Finset.image_congr (fun i hi => (eq i (.inl hi)).symm)).trans h.arr_image
  have ch : W.chordLabels.image q = V.chordLabels := (Finset.image_congr (fun i hi => (eq i (.inr hi)).symm)).trans h.ch_image
  exact ⟨fun i => by rw [← ar]; simp,fun i => by rw [← ch]; simp,
    fun i hi => eq i (.inl hi) ▸ h.dir i hi,fun i hi => eq i hi ▸ h.sign i hi,
    fun i hi j hj e f => by rw [← eq i hi,← eq j hj]; exact h.lt i hi j hj e f⟩

theorem align_fresh : ∃ q : Equiv.Perm ℕ, Rel W V sg tg q ∧
    (∀ i, W.Active i → q i = r i) ∧ q W.fresh = V.fresh ∧ q (W.fresh+1) = V.fresh+1 := by
  let z := W.fresh
  let w := V.fresh
  let p := pairPerm (r z) (r (z+1)) w (w+1)
  let q := r.trans p
  have same (i : ℕ) (hi : W.Active i) : q i = r i := by
    have ai := mem_union.mpr hi
    have bi := mem_union.mpr ((h.active _).mp hi)
    apply pairPerm_fixed
    · exact r.injective.ne (fun e => W.fresh_not_mem 0 (show z ∈ W.arrows ∪ W.chordLabels from e ▸ ai))
    · exact r.injective.ne (fun e => W.fresh_not_mem 1 (e ▸ ai))
    · exact fun e => V.fresh_not_mem 0 (show w ∈ V.arrows ∪ V.chordLabels from e ▸ bi)
    · exact fun e => V.fresh_not_mem 1 (e ▸ bi)
  exact ⟨q,h.agree (fun i hi => (same i hi).symm),same,
    pairPerm_left (r.injective.ne (by omega)) (by omega),pairPerm_right ..⟩

theorem reverse_pair {a : ℕ} (ha : a ∈ W.arrows) :
    Rel (W.reverse a) (V.reverse (r a)) (BackwardSplit.changedSigns sg a)
      (BackwardSplit.changedSigns tg (r a)) r := by
  refine ⟨h.arr,h.ch,?_,?_,h.lt⟩
  · intro i hi
    by_cases eq : i=a
    · subst i; simp [reverse]
    · simpa [reverse,Function.update_of_ne eq,Function.update_of_ne (r.injective.ne eq)] using h.dir i hi
  · intro i hi
    by_cases eq : i=a
    · subst i; simp [BackwardSplit.changedSigns,h.sign _ (.inl ha)]
    · simpa [BackwardSplit.changedSigns,Function.update_of_ne eq,Function.update_of_ne (r.injective.ne eq)] using h.sign i hi

theorem singular_pair {a : ℕ} (ha : a ∈ W.arrows) :
    Rel (W.singularize a) (V.singularize (r a)) (BackwardSplit.changedSigns sg a)
      (BackwardSplit.changedSigns tg (r a)) r := by
  have inc (i) : (W.singularize a).Active i → W.Active i := by
    rintro (hi|hi)
    · exact .inl (mem_erase.mp hi).2
    · rcases mem_insert.mp hi with rfl|hc
      · exact .inl ha
      · exact .inr hc
  refine ⟨fun i => by simp [singularize,h.arr i],fun i => by simp [singularize,h.ch i],
    fun i hi => h.dir i (mem_erase.mp hi).2,?_,fun i hi j hj => h.lt i (inc i hi) j (inc j hj)⟩
  intro i hi
  by_cases eq : i=a
  · subst i; simp [BackwardSplit.changedSigns,h.sign _ (.inl ha)]
  · simpa [BackwardSplit.changedSigns,Function.update_of_ne eq,Function.update_of_ne (r.injective.ne eq)] using h.sign i (inc i hi)

end Rel

private def tag (u v : ℕ) (i : ℕ) : ℕ ⊕ Fin 2 :=
  if i=u then .inr 0 else if i=v then .inr 1 else .inl i

private theorem tag_map (r : Equiv.Perm ℕ) (u v i : ℕ) :
    tag (r u) (r v) (r i) = Sum.map r id (tag u v i) := by
  unfold tag
  simp only [Equiv.apply_eq_iff_eq]
  split <;> first | rfl | split <;> rfl

private theorem addr_map (r : Equiv.Perm ℕ) (a c : ℕ) (e p t : Bool) (i : ℕ ⊕ Fin 2) (f : Bool) :
    chordPullAddress (r a) (r c) e p t (Sum.map r id i,f) =
      Prod.map (Prod.map r id) id (chordPullAddress a c e p t (i,f)) := by
  cases i with
  | inl i =>
    by_cases b : (i,f)=(a,e)
    · simp only [Prod.mk.injEq] at b; obtain ⟨rfl,rfl⟩ := b; simp [chordPullAddress]
    · have b' : (r i,f) ≠ (r a,e) := by simpa using b
      simp [chordPullAddress,b,b']
  | inr i =>
    simp only [Sum.map_inr,id_eq,chordPullAddress]; split <;> rfl

private theorem branch_pos (W : GPVPositionedWord) (a c : ℕ) (e p : Bool) (q : Finset ℕ) (i : ℕ) (f : Bool) :
    (branch W a c e p q).pos (i,f) = chordPullPosition W.pos a c e p (tag W.fresh (W.fresh+1) i,f) := by
  unfold branch pull tag
  dsimp only
  split <;> first | rfl | split <;> rfl

theorem Rel.pull_pair {W V : GPVPositionedWord} {sg tg : ℕ → Bool} {r : Equiv.Perm ℕ}
    (h : Rel W V sg tg r) {a c : ℕ} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (h0 : r W.fresh = V.fresh) (h1 : r (W.fresh+1) = V.fresh+1) (e p l s : Bool)
    (q : Finset ℕ) (sub : q ⊆ {a,W.fresh,W.fresh+1}) :
    Rel (branch W a c e p q) (branch V (r a) (r c) e p (q.image r))
      (branchSigns W sg l s) (branchSigns V tg l s) r := by
  let remote := decide (W.pos (a,!e) < W.pos (c,true))
  have remEq : decide (V.pos (r a,!e) < V.pos (r c,true)) = remote :=
    decide_eq_decide.mpr (h.lt a (.inl ha) c (.inr hc) (!e) true).symm
  have act (i) (hi : (branch W a c e p q).Active i) : W.Active i ∨ i=W.fresh ∨ i=W.fresh+1 := by
    rcases hi with (hi|hi)
    · rcases mem_union.mp hi with hb|hq
      · exact .inl (.inl (mem_erase.mp hb).2)
      · rcases (show i=a ∨ i=W.fresh ∨ i=W.fresh+1 by simpa using sub hq) with rfl|z
        · exact .inl (.inl ha)
        · exact .inr z
    · exact .inl (.inr hi)
  let addr := fun i f => chordPullAddress a c e p remote (tag W.fresh (W.fresh+1) i,f)
  have old (i f) (hi : (branch W a c e p q).Active i) : W.Active (addr i f).1.1 := by
    apply chordPullAddress_old_label (a := a) (c := c) e p remote _ {j : ℕ | W.Active j} (Or.inl ha) (Or.inr hc)
    intro j hj
    change tag W.fresh (W.fresh+1) i = Sum.inl j at hj
    rcases act i hi with hi|rfl|rfl
    · have nu : i ≠ W.fresh := fun E => W.fresh_not_mem 0 (show W.fresh ∈ _ from E ▸ mem_union.mpr hi)
      have nv : i ≠ W.fresh+1 := fun E => W.fresh_not_mem 1 (E ▸ mem_union.mpr hi)
      simp [tag,nu,nv] at hj; exact hj ▸ hi
    · simp [tag] at hj
    · simp [tag] at hj
  have x (i f) :
      (branch W a c e p q).pos (i,f) = 4*W.pos (addr i f).1 + (addr i f).2 ∧ (addr i f).2 < 4 := by
    rw [branch_pos]
    exact chordPullPosition_eq_address W.pos a c e p (tag W.fresh (W.fresh+1) i,f)
  have y (i f) : (branch V (r a) (r c) e p (q.image r)).pos (r i,f) =
        4*V.pos (r (addr i f).1.1,(addr i f).1.2) + (addr i f).2 := by
    have H := (chordPullPosition_eq_address V.pos (r a) (r c) e p
      (tag V.fresh (V.fresh+1) (r i),f)).1
    rw [remEq,← h1,← h0,tag_map,addr_map] at H
    rw [branch_pos]
    rw [← h1,← h0,tag_map]
    exact H
  refine ⟨fun i => by simp [branch,pull,h.arr i],h.ch,?_,?_,?_⟩
  · intro i hi
    change (if i = W.fresh ∨ i=W.fresh+1 then remote == e else W.forward i) =
      (if r i = V.fresh ∨ r i=V.fresh+1 then _ else V.forward (r i))
    rw [← h1,← h0,remEq]; simp only [Equiv.apply_eq_iff_eq]
    split
    · rfl
    · rename_i none; apply h.dir
      rcases mem_union.mp hi with he|hq
      · exact (mem_erase.mp he).2
      · rcases (show i=a ∨ i=W.fresh ∨ i=W.fresh+1 by simpa using sub hq) with rfl|z
        · exact ha
        · exact (none z).elim
  · intro i hi
    unfold branchSigns pullSign
    rw [← h1,← h0]; simp only [Equiv.apply_eq_iff_eq]
    split
    · rfl
    · rename_i u; split
      · rfl
      · rename_i v; exact h.sign i ((act i hi).resolve_right (not_or.mpr ⟨u,v⟩))
  · intro i hi j hj f g
    rw [(x i f).1,(x j g).1,y,y]
    have p1 := h.lt _ (old i f hi) _ (old j g hj) (addr i f).1.2 (addr j g).1.2
    have p2 := h.lt _ (old j g hj) _ (old i f hi) (addr j g).1.2 (addr i f).1.2
    have lo := (x i f).2
    have hi' := (x j g).2
    change (W.pos (addr i f).1 < W.pos (addr j g).1 ↔ _) at p1
    change (W.pos (addr j g).1 < W.pos (addr i f).1 ↔ _) at p2
    omega
end
end KnotRemanence.GPVPositionedWord.Weight
