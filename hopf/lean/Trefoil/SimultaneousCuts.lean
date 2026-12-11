import TrexagonCompat
import Trefoil.GenericSecants
import Trefoil.PhysicalTransition

namespace Trefoil
open Set Filter Metric
open scoped Topology

private theorem choose_disjoint_events {ι α : Type*} (events : ι → α → Set ℝ)
    (valid : ι → α → Prop) [Nonempty α] (F : Finset ι)
    (chooseOne : ∀ i ∈ F, ∀ bad : Set ℝ, bad.Finite →
      ∃ x, valid i x ∧ (events i x).Finite ∧ Disjoint (events i x) bad) :
    ∃ c : ι → α, (∀ i ∈ F, valid i (c i) ∧ (events i (c i)).Finite) ∧
      (F : Set ι).PairwiseDisjoint (fun i => events i (c i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp⟩
  | @insert i F fresh ih =>
    obtain ⟨c,ok,apart⟩ := ih (fun j hj => chooseOne j (Finset.mem_insert_of_mem hj))
    let bad := ⋃ j ∈ (F : Set ι), events j (c j)
    obtain ⟨x,hx,fx,dx⟩ := chooseOne i (Finset.mem_insert_self ..) bad
      (F.finite_toSet.biUnion (fun j hj => (ok j hj).2))
    let c' := Function.update c i x
    have old {j} (h : j ∈ F) : c' j = c j :=
      Function.update_of_ne (show j ≠ i from fun e => fresh (e ▸ h)) ..
    have newI : c' i=x := Function.update_self ..
    refine ⟨c',?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · simpa only [newI] using! And.intro hx fx
      · simpa only [old h] using! ok j h
    · intro j hj k hk neq
      change Disjoint (events j (c' j)) (events k (c' k))
      rcases Finset.mem_insert.mp hj with rfl|h <;> rcases Finset.mem_insert.mp hk with rfl|g
      · exact (neq rfl).elim
      · rw [newI,old g]; exact dx.mono_right (subset_iUnion₂_of_subset k g Subset.rfl)
      · rw [newI,old h]; exact (dx.mono_right (subset_iUnion₂_of_subset j h Subset.rfl)).symm
      · rw [old h,old g]; exact apart h g neq

def cutArc (K : AnalyticKnot) (c : ℝ × ℝ) := K.curve '' Icc c.1 c.2
noncomputable def cutEdge (K : AnalyticKnot) (c : ℝ × ℝ) := edge (K.curve c.1) (K.curve c.2) '' Icc 0 1
noncomputable def returnEdge (K : AnalyticKnot) (a s : ℝ) := edge (K.curve s) (K.curve a) '' Icc 0 1

noncomputable def cutExterior (K : AnalyticKnot) (a s : ℝ) (F : Finset ℝ) (c : ℝ → ℝ × ℝ) :=
  K.curve '' {x ∈ Icc a s | ∀ i ∈ F, x ∉ Ioo (c i).1 (c i).2} ∪ returnEdge K a s

noncomputable def multiShortcut (K : AnalyticKnot) (a s : ℝ) (F : Finset ℝ) (c : ℝ → ℝ × ℝ) :=
  cutExterior K a s F c ∪ ⋃ i ∈ (F : Set ℝ), cutEdge K (c i)

private def canReplace (K : AnalyticKnot) (a b : ℝ) (W : Set Space) (c : ℝ × ℝ) : Prop :=
  ∀ S ⊆ (K.curve '' Icc a c.1 ∪ K.curve '' Icc c.2 b) ∪ returnEdge K a b,
    ∀ E ⊆ Wᶜ, AmbientIsotopic ((S ∪ E) ∪ cutArc K c) ((S ∪ E) ∪ cutEdge K c)

private theorem install_cuts (K : AnalyticKnot) {a b : ℝ} (F : Finset ℝ) (c : ℝ → ℝ × ℝ)
    (W : ℝ → Set Space) (apart : (F:Set ℝ).PairwiseDisjoint W)
    (ordered : ∀ i ∈ F, a ≤ (c i).1 ∧ (c i).2 ≤ b)
    (locality : ∀ i ∈ F, cutArc K (c i) ⊆ W i ∧ cutEdge K (c i) ⊆ W i)
    (swap : ∀ i ∈ F, canReplace K a b (W i) (c i)) :
    AmbientIsotopic (shortcut K a b) (multiShortcut K a b F c) := by
  classical
  let base := cutExterior K a b F c
  let piece (J : Finset ℝ) (i : ℝ) := if i ∈ J then cutEdge K (c i) else cutArc K (c i)
  let movie (J : Finset ℝ) := base ∪ ⋃ i ∈ (F : Set ℝ), piece J i
  have start : movie ∅ = shortcut K a b := by
    ext x; constructor
    · rintro ((⟨s,⟨h,_⟩,rfl⟩|h)|h)
      · exact Or.inl ⟨s,h,rfl⟩
      · exact Or.inr h
      · obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp h
        obtain ⟨s,hs,rfl⟩ : x ∈ cutArc K (c i) := by simpa [piece] using! hh
        exact Or.inl ⟨s,⟨(ordered i hi).1.trans hs.1,hs.2.trans (ordered i hi).2⟩,rfl⟩
    · rintro (⟨s,hs,rfl⟩|h)
      · by_cases h : ∀ i ∈ F, s ∉ Ioo (c i).1 (c i).2
        · exact Or.inl (Or.inl ⟨s,⟨hs,h⟩,rfl⟩)
        · push_neg at h; obtain ⟨i,hi,u⟩ := h
          exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,by simpa [piece] using!
            (show K.curve s ∈ cutArc K (c i) from ⟨s,Ioo_subset_Icc_self u,rfl⟩)⟩)
      · exact Or.inl (Or.inr h)
  have decomposition (i : ℝ) (hi : i ∈ F) (J : Finset ℝ) :
      movie J = (base ∪ ⋃ j ∈ (↑(F.erase i) : Set ℝ), piece J j) ∪ piece J i := by
    ext x; simp only [movie,mem_union,mem_iUnion,Finset.mem_coe,Finset.mem_erase]
    constructor
    · rintro (h|⟨j,hj,k⟩)
      · exact Or.inl (Or.inl h)
      · rcases eq_or_ne j i with rfl|ne
        · exact Or.inr k
        · exact Or.inl (Or.inr ⟨j,⟨ne,hj⟩,k⟩)
    · rintro ((h|⟨j,⟨_,hj⟩,k⟩)|k)
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,k⟩
      · exact Or.inr ⟨i,hi,k⟩
  have steps (J : Finset ℝ) (sub : J ⊆ F) : AmbientIsotopic (movie ∅) (movie J) := by
    induction J using Finset.induction_on with
    | empty => exact AmbientIsotopic.refl _
    | @insert i J fresh ih =>
      have hi := sub (Finset.mem_insert_self ..)
      apply (ih (fun _ h => sub (Finset.mem_insert_of_mem h))).trans
      rw [decomposition i hi J,decomposition i hi (insert i J)]
      have other : (⋃ j ∈ (↑(F.erase i) : Set ℝ), piece (insert i J) j) =
          ⋃ j ∈ (↑(F.erase i) : Set ℝ), piece J j := by
        apply iUnion_congr; intro j; apply iUnion_congr; intro hj
        simp [piece,(Finset.mem_erase.mp hj).1]
      rw [other]
      simp only [piece,Finset.mem_insert_self,if_true,if_neg fresh]
      apply swap i hi
      · rintro x (⟨s,⟨hs,hm⟩,rfl⟩|h)
        · rcases le_or_gt s (c i).1 with h|h
          · exact Or.inl (Or.inl ⟨s,⟨hs.1,h⟩,rfl⟩)
          · exact Or.inl (Or.inr ⟨s,⟨le_of_not_gt (fun g => hm i hi ⟨h,g⟩),hs.2⟩,rfl⟩)
        · exact Or.inr h
      · rintro x hx hW
        obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp hx
        have jj := Finset.mem_erase.mp hj
        apply Set.disjoint_left.mp (apart jj.2 hi jj.1) _ hW
        split_ifs at mem with test
        · exact (locality j jj.2).2 mem
        · exact (locality j jj.2).1 mem
  have fin : movie F = multiShortcut K a b F c := by
    apply congrArg (fun U => base ∪ U)
    apply iUnion_congr; intro i; apply iUnion_congr; intro hi
    simp [piece,show i∈F from hi]
  simpa only [start,fin] using! steps F Subset.rfl

structure ResolvedSweep (K : AnalyticKnot) (a L R : ℝ) where
  sites : Finset ℝ
  cut : ℝ → ℝ × ℝ
  room : ℝ → Set Space
  openRoom : ∀ i, IsOpen (room i)
  apart : (sites : Set ℝ).PairwiseDisjoint room
  order : ∀ i ∈ sites, a < (cut i).1 ∧ (cut i).1 < i ∧ i < (cut i).2 ∧ (cut i).2 < L
  localArc : ∀ i ∈ sites, cutArc K (cut i) ⊆ room i
  localEdge : ∀ i ∈ sites, cutEdge K (cut i) ⊆ room i
  clear : ∀ i ∈ sites, Disjoint (edge (K.curve (cut i).1) (K.curve (cut i).2) '' Ioo 0 1)
    (K.curve '' Icc a (cut i).1 ∪ K.curve '' Icc (cut i).2 R)
  left : AmbientIsotopic (shortcut K a L) (multiShortcut K a L sites cut)
  right : AmbientIsotopic (shortcut K a R) (multiShortcut K a R sites cut)
  retained : ∀ s ∈ Icc L R, ∀ x ∈ Ioo a s, ∀ w ∈ Ioo (0:ℝ) 1,
    K.curve x = edge (K.curve a) (K.curve s) w →
    ∃ i ∈ sites, x ∈ Ioo (cut i).1 (cut i).2
  finiteEvents : ∀ i ∈ sites, (secantEvents K a (cut i).1 (cut i).2 L R).Finite
  separateTimes : (sites : Set ℝ).PairwiseDisjoint (fun i => secantEvents K a (cut i).1 (cut i).2 L R)
  originalRegularAtEvents : ∀ i ∈ sites, ∀ b ∈ secantEvents K a (cut i).1 (cut i).2 L R, ¬contact K a b
  interiorTimes : ∀ i ∈ sites, secantEvents K a (cut i).1 (cut i).2 L R ⊆ Ioo L R
  transverse : ∀ i ∈ sites, ∀ b ∈ secantEvents K a (cut i).1 (cut i).2 L R,
    LinearIndependent ℝ ![deriv K.curve b,K.curve (cut i).2-K.curve (cut i).1,K.curve b-K.curve a]

private structure ValidCut (K : AnalyticKnot) (a L R u : ℝ) (W : Set Space) (c : ℝ × ℝ) : Prop where
  order : a < c.1 ∧ c.1 < u ∧ u < c.2 ∧ c.2 < L
  arc : cutArc K c ⊆ W
  segment : cutEdge K c ⊆ W
  clear : Disjoint (edge (K.curve c.1) (K.curve c.2) '' Ioo 0 1)
    (K.curve '' Icc a c.1 ∪ K.curve '' Icc c.2 R)
  left : canReplace K a L W c
  right : canReplace K a R W c
  regular : ∀ b ∈ secantEvents K a c.1 c.2 L R,
    LinearIndependent ℝ ![deriv K.curve b,K.curve c.2-K.curve c.1,K.curve b-K.curve a]
  originalRegular : ∀ b ∈ secantEvents K a c.1 c.2 L R, ¬contact K a b
  interior : secantEvents K a c.1 c.2 L R ⊆ Ioo L R

theorem resolve_physical_event_localized (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    {a p t R : ℝ} (ha : a ∈ Ico 0 1) (pt : p<t) (tR : t<R) (Ra : R<a+1)
    (hit : contact K a t) (left : ∀ s ∈ Ico p t, ¬contact K a s)
    (right : ∀ s ∈ Ioc t R, ¬contact K a s) (ε : ℝ) (pos : 0<ε) :
    ∃ L ∈ Ioo p t, ∃ D : ResolvedSweep K a L R,
      (∀ i, D.room i ⊆ ball (K.curve i) ε) ∧
      (∀ i, i∈D.sites ↔ i∈Ioo a t ∧ ∃ z∈Ioo (0:ℝ) 1, K.curve i=edge (K.curve a) (K.curve t) z) := by
  classical
  let H := {u ∈ Ioo a t | ∃ z ∈ Ioo (0:ℝ) 1, K.curve u=edge (K.curve a) (K.curve t) z}
  have finiteH : H.Finite := by
    apply (finite_line_hits K (K.curve a) (K.curve t-K.curve a) a t).subset
    rintro u ⟨hu,z,_,eq⟩
    refine ⟨Ioo_subset_Icc_self hu,z,?_⟩
    rw [eq]; dsimp [edge]; module
  let F := finiteH.toFinset
  have iffH (u) : u ∈ F ↔ u ∈ H := finiteH.mem_toFinset
  have nonemptyF : F.Nonempty := by
    obtain ⟨u,h⟩ := hit; exact ⟨u,(iffH u).mpr h⟩
  let last := F.max' nonemptyF
  have lastEarly := ((iffH _).mp (F.max'_mem nonemptyF)).1.2
  obtain ⟨L,pL,Lt⟩ := nonempty_Ioo.mpr (max_lt pt lastEarly)
  have lr := Lt.trans tR
  have hL : p<L := (le_max_left ..).trans_lt pL
  have earlier {i} (hi : i∈F) : i<L := (F.le_max' i hi).trans_lt ((le_max_right ..).trans_lt pL)
  have inj : InjOn K.curve H := by
    intro u hu v hv eq
    rcases lt_trichotomy u v with h|h|h
    · exact (distinct_in_turn K ha hu.1.1.le h (hv.1.2.trans (tR.trans Ra)) eq.symm).elim
    · exact h
    · exact (distinct_in_turn K ha hv.1.1.le h (hu.1.2.trans (tR.trans Ra)) eq).elim
  obtain ⟨U,openU,disj⟩ := (finiteH.image K.curve).t2_separation
  let W (u : ℝ) := U (K.curve u) ∩ ball (K.curve u) ε
  have Wo (u : ℝ) : IsOpen (W u) := (openU _).2.inter isOpen_ball
  have Wm (u : ℝ) : K.curve u∈W u := ⟨(openU _).1,mem_ball_self pos⟩
  have disjW : (F:Set ℝ).PairwiseDisjoint W := by
    intro u hu v hv ne
    have h := (iffH u).mp hu
    have k := (iffH v).mp hv
    exact (disj (mem_image_of_mem _ h) (mem_image_of_mem _ k) (fun e => ne (inj h k e))).mono inter_subset_left inter_subset_left
  let ev (u : ℝ) (c : ℝ × ℝ) := secantEvents K a c.1 c.2 L R
  have selectOne (u) (hu : u∈F) (bad : Set ℝ) (finiteBad : bad.Finite) :
      ∃ c, ValidCut K a L R u (W u) c ∧ (ev u c).Finite ∧ Disjoint (ev u c) bad := by
    have au := ((iffH u).mp hu).1.1
    have ub := earlier hu
    obtain ⟨d,dp,D⟩ := local_cut_protected K ha au ub (lr.trans Ra) (left L ⟨hL.le,Lt⟩)
      (Wo _) (Wm _)
    obtain ⟨e,ep,E⟩ := local_cut_protected K ha au (ub.trans lr) Ra (right R ⟨tR,le_rfl⟩)
      (Wo _) (Wm _)
    let δ := min d e
    have δp : 0 < δ := lt_min dp ep
    obtain ⟨l,hl⟩ := nonempty_Ioo.mpr (max_lt au (show u-δ<u by linarith))
    have al : a<l := (le_max_left ..).trans_lt hl.1
    have low : u-δ<l := (le_max_right ..).trans_lt hl.1
    have lt : u < min L (u+δ) := lt_min ub (by linarith)
    obtain ⟨r,hr,_,fin,miss,reg⟩ := generic_inscribed_secant K np
      (distinct_in_turn K ha le_rfl al (hl.2.trans (ub.trans (lr.trans Ra)))) lt
      (hf := finiteBad.union (toFinite ({L,R,t}:Set ℝ))) (hs := finite_empty)
    have nearL : l ∈ ball u δ := by rw [Real.ball_eq_Ioo]; exact ⟨low,by linarith [hl.2]⟩
    have nearR : r ∈ ball u δ := by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1],hr.2.trans_le (min_le_right ..)⟩
    have dl := ball_subset_ball (min_le_left d e) nearL
    have dr := ball_subset_ball (min_le_left d e) nearR
    have el := ball_subset_ball (min_le_right d e) nearL
    have er := ball_subset_ball (min_le_right d e) nearR
    have cd := D l dl r dr (hl.2.trans hr.1)
    have ce := E l el r er (hl.2.trans hr.1)
    refine ⟨(l,r),⟨⟨al,hl.2,hr.1,hr.2.trans_le (min_le_left ..)⟩,cd.1,cd.2.1,ce.2.2.2.2,
      cd.2.2.1,ce.2.2.1,reg,?_,?_⟩,fin,miss.mono_right subset_union_left⟩
    · intro b hb
      rcases lt_trichotomy b t with h|rfl|h
      · exact left b ⟨hL.le.trans hb.1.1,h⟩
      · exact (Set.disjoint_left.mp miss hb (Or.inr (by simp))).elim
      · exact right b ⟨h,hb.1.2⟩
    intro b hb
    have avoid := Set.disjoint_left.mp miss hb
    refine ⟨lt_of_le_of_ne hb.1.1 ?_,lt_of_le_of_ne hb.1.2 ?_⟩
    · rintro rfl; exact avoid (Or.inr (by simp))
    · rintro rfl; exact avoid (Or.inr (by simp))
  obtain ⟨c,good,sep⟩ := choose_disjoint_events ev (fun i => ValidCut K a L R i (W i)) F selectOne
  have v (i) (hi : i∈F) := (good i hi).1
  have loc (i) (hi : i∈F) := And.intro (v i hi).arc (v i hi).segment
  refine ⟨L,⟨hL,Lt⟩,{
    sites := F, cut := c, room := W, openRoom := Wo, apart := disjW
    order := fun i hi => (v i hi).order, localArc := fun i hi => (v i hi).arc, localEdge := fun i hi => (v i hi).segment
    clear := fun i hi => (v i hi).clear
    left := install_cuts K F c W disjW (fun i hi => ⟨(v i hi).order.1.le,(v i hi).order.2.2.2.le⟩) loc (fun i hi => (v i hi).left)
    right := install_cuts K F c W disjW (fun i hi => ⟨(v i hi).order.1.le,((v i hi).order.2.2.2.trans lr).le⟩) loc (fun i hi => (v i hi).right)
    finiteEvents := fun i hi => (good i hi).2, separateTimes := sep
    originalRegularAtEvents := fun i hi => (v i hi).originalRegular
    interiorTimes := fun i hi => (v i hi).interior, transverse := fun i hi => (v i hi).regular
    retained := ?_ },fun _ => inter_subset_right,iffH⟩
  intro s hs x hx w hw eq
  have event : contact K a s := ⟨x,hx,w,hw,eq⟩
  rcases lt_trichotomy s t with h|rfl|h
  · exact (left s ⟨hL.le.trans hs.1,h⟩ event).elim
  · have hxF := (iffH x).mpr ⟨hx,w,hw,eq⟩
    exact ⟨x,hxF,(v x hxF).order.2.1,(v x hxF).order.2.2.1⟩
  · exact (right s ⟨h,hs.2⟩ event).elim

theorem resolve_physical_event (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    {a p t R : ℝ} (ha : a ∈ Ico 0 1) (pt : p<t) (tR : t<R) (Ra : R<a+1)
    (hit : contact K a t) (left : ∀ s ∈ Ico p t, ¬contact K a s)
    (right : ∀ s ∈ Ioc t R, ¬contact K a s) :
    ∃ L ∈ Ioo p t, Nonempty (ResolvedSweep K a L R) := by
  obtain ⟨L,hl,D,_,_⟩ := resolve_physical_event_localized K np ha pt tR Ra hit left right 1 zero_lt_one
  exact ⟨L,hl,⟨D⟩⟩

end Trefoil
