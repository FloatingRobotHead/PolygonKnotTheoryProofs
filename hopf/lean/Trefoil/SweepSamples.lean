import TrexagonCompat
import Trefoil.FiniteSweep
import Mathlib.Data.Finset.Sort

namespace Trefoil
open Set Filter
open scoped Topology

theorem samples_of_finite_contacts_before (K : AnalyticKnot) {a : ℝ} (ha : a ∈ Ico 0 1)
    (finite : {t ∈ Ioo a (a+1) | contact K a t}.Finite)
    {cutoff : ℝ} (after : a < cutoff) :
    ∃ s : Sweep K, s.anchor=a ∧ s.time 0 < cutoff := by
  classical
  let C := {t ∈ Ioo a (a+1) | contact K a t}
  obtain ⟨l,L,start⟩ := Cap.all_starting_caps K a
  obtain ⟨r,R,finish⟩ := Cap.all_terminal_caps K ha
  obtain ⟨p,hp'⟩ := nonempty_Ioo.mpr (lt_min (lt_min L (show a<a+1 by linarith)) after)
  have hp : p ∈ Ioo a (min l (a+1)) := ⟨hp'.1,(lt_min_iff.mp hp'.2).1⟩
  obtain ⟨q,hq⟩ := nonempty_Ioo.mpr (max_lt R (lt_min_iff.mp hp.2).2)
  have pq : p<q := (le_max_right r p).trans_lt hq.1
  have init := start p ⟨hp.1,(lt_min_iff.mp hp.2).1⟩
  have term := finish q ⟨(le_max_left r p).trans_lt hq.1,hq.2⟩
  have between {t} (ht : t∈C) : p<t ∧ t<q := by
    have lbound : l≤t := le_of_not_gt (fun e => (start t ⟨ht.1.1,e⟩).2.1 ht.2)
    have rbound : t≤r := le_of_not_gt (fun e => (finish t ⟨e,ht.1.2⟩).2.1 ht.2)
    exact ⟨(lt_min_iff.mp hp.2).1.trans_le lbound,rbound.trans_lt ((le_max_left r p).trans_lt hq.1)⟩
  have sep (x y : ℝ) (lt : x<y) : ∃ m ∈ Ioo x y, m∉C := by
    obtain ⟨m,safe,inside⟩ := (finite.countable.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr lt)
    exact ⟨m,inside,safe⟩
  let pairs := {v : ℝ × ℝ | v ∈ C ×ˢ C ∧ v.1<v.2}
  have fpair : pairs.Finite := (finite.prod finite).subset (fun _ h => h.1)
  let m (v : pairs) := (sep v.val.1 v.val.2 v.property.2).choose
  have selected (v : pairs) : m v ∈ Ioo v.val.1 v.val.2 ∧ m v ∉ C :=
    (sep v.val.1 v.val.2 v.property.2).choose_spec
  letI : Finite pairs := fpair.to_subtype
  let S := insert p (insert q (range m))
  have fs : S.Finite := ((finite_range m).insert q).insert p
  have prop {x} (hx : x∈S) : x∈Icc p q ∧ ¬contact K a x := by
    rcases hx with eq|eq|⟨v,rfl⟩
    · subst x; exact ⟨left_mem_Icc.mpr pq.le,init.2.1⟩
    · subst x; exact ⟨right_mem_Icc.mpr pq.le,term.2.1⟩
    · have h := selected v
      have lo := (between v.property.1.1).1.trans h.1.1
      have hi := h.1.2.trans (between v.property.1.2).2
      exact ⟨⟨lo.le,hi.le⟩,fun c => h.2 ⟨⟨hp.1.trans lo,hi.trans hq.2⟩,c⟩⟩
  let F := fs.toFinset
  have fp : p ∈ F := fs.mem_toFinset.mpr (Or.inl rfl)
  have fq : q ∈ F := fs.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  have cardPos := Finset.card_pos.mpr (show F.Nonempty from ⟨p,fp⟩)
  let n := F.card-1
  have size : F.card=n+1 := by dsimp [n];omega
  let f := F.orderEmbOfFin size
  have member (i) : f i∈S := fs.mem_toFinset.mp (F.orderEmbOfFin_mem size i)
  have index {x : ℝ} (h : x∈F) : ∃ i, f i=x := by
    have e := F.range_orderEmbOfFin size
    change x ∈ range (F.orderEmbOfFin size);rw [e];exact h
  obtain ⟨ip,ep⟩ := index fp
  obtain ⟨iq,eq⟩ := index fq
  have first : f 0=p := le_antisymm ((f.monotone (Fin.zero_le ip)).trans_eq ep) (prop (member 0)).1.1
  have last : f (Fin.last n)=q := le_antisymm (prop (member _)).1.2
    (eq ▸ f.monotone (Fin.le_last iq))
  have turn (i) : f i ∈ Ioo a (a+1) := ⟨hp.1.trans_le (prop (member i)).1.1,
    lt_of_le_of_lt (prop (member i)).1.2 hq.2⟩
  refine ⟨⟨a,n,f,turn,f.strictMono,fun i => (prop (member i)).2,?_,by simpa only [first] using! init.2.2.mpr trivial,
    by rw [last];exact ⟨fun h => term.2.2.trans h,fun h => term.2.2.symm.trans h⟩⟩,rfl,by change f 0 < cutoff; rw [first]; exact (lt_min_iff.mp hp'.2).2⟩
  intro i
  have impossible (x y : ℝ) (X : x ∈ Ioo (f i.castSucc) (f i.succ)) (cx : contact K a x)
      (Y : y ∈ Ioo (f i.castSucc) (f i.succ)) (cy : contact K a y) (xy : x<y) : False := by
    let v : pairs := ⟨(x,y),⟨⟨⟨⟨(turn _).1.trans X.1,X.2.trans (turn _).2⟩,cx⟩,
      ⟨⟨(turn _).1.trans Y.1,Y.2.trans (turn _).2⟩,cy⟩⟩,xy⟩⟩
    have inside := (selected v).1
    obtain ⟨k,K⟩ := index (fs.mem_toFinset.mpr (show m v∈S from Or.inr (Or.inr ⟨v,rfl⟩)))
    have le : i.castSucc < k := f.lt_iff_lt.mp (K.symm ▸ X.1.trans inside.1)
    have ge : k < i.succ := f.lt_iff_lt.mp (K.symm ▸ inside.2.trans Y.2)
    have L : i.val < k.val := le
    have G : k.val < i.val+1 := ge
    omega
  rintro x ⟨hx,cx⟩ y ⟨hy,cy⟩
  exact le_antisymm (le_of_not_gt (impossible y x hy cy hx cx)) (le_of_not_gt (impossible x y hx cx hy cy))

theorem samples_of_finite_contacts (K : AnalyticKnot) {a : ℝ} (ha : a ∈ Ico 0 1)
    (finite : {t ∈ Ioo a (a+1) | contact K a t}.Finite) :
    ∃ s : Sweep K, s.anchor=a := by
  obtain ⟨s,eq,_⟩ := samples_of_finite_contacts_before K ha finite (lt_add_one a)
  exact ⟨s,eq⟩

theorem adjacent_change (K : AnalyticKnot) (np : ¬LiesInPlane K) (knotted : ¬IsUnknot (range K.curve)) :
    ∃ (s : Sweep K) (i : Fin s.n), IsUnknot (shortcut K s.anchor (s.time i.castSucc)) ∧
      ¬IsUnknot (shortcut K s.anchor (s.time i.succ)) := by
  obtain ⟨a,ha,_,_,fin⟩ := exposed_finite_sweep K np ∅ (finite_empty.countable)
  obtain ⟨s,_⟩ := samples_of_finite_contacts K ha fin
  obtain ⟨i,yes,no⟩ := first_loss (fun j => IsUnknot (shortcut K s.anchor (s.time j)))
    s.initial (fun h => knotted (s.terminal.mp h))
  exact ⟨s,i,yes,no⟩

theorem adjacent_shortcuts (K : AnalyticKnot) (np : ¬LiesInPlane K) (knotted : ¬IsUnknot (range K.curve))
    (skip : Set ℝ) (countable : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ p q : ℝ, p∈Ioo a (a+1) ∧ q∈Ioo a (a+1) ∧ p<q ∧
      ¬contact K a p ∧ ¬contact K a q ∧ IsUnknot (shortcut K a p) ∧ ¬IsUnknot (shortcut K a q) ∧
      {r ∈ Ioo p q | contact K a r}.Subsingleton := by
  obtain ⟨a,ha,good,exposed,fin⟩ := exposed_finite_sweep K np skip countable
  obtain ⟨s,eq⟩ := samples_of_finite_contacts K ha fin
  obtain ⟨i,yes,no⟩ := first_loss (fun j => IsUnknot (shortcut K s.anchor (s.time j)))
    s.initial (fun h => knotted (s.terminal.mp h))
  subst a
  exact ⟨s.anchor,ha,good,exposed,s.time i.castSucc,s.time i.succ,s.inTurn _,s.inTurn _,
    s.ordered (Fin.castSucc_lt_succ (i := i)),s.regularSamples _,s.regularSamples _,yes,no,s.isolated i⟩

end Trefoil
