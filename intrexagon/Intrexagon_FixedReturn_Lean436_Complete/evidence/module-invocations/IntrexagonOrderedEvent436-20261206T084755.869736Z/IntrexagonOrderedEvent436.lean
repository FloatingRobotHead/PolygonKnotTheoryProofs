import TrexagonCompat
import Trefoil.SimultaneousGoodPlaneCuts
import IntrexagonSourceOrderedCuts436

/-!
# Source-ordered good cuts

Each later private room is chosen away from every already recorded return.
The finite choice is in source order; crossing times may occur in any order.
-/

namespace Trefoil.OneHole.Extraction
open Set Metric Filter Tangle
open scoped Topology
noncomputable section
open private good_secant_event from Trefoil.AnchoredLossResolution
open private install_cuts ValidCut ValidCut.mk ValidCut.order ValidCut.arc ValidCut.segment ValidCut.clear ValidCut.left ValidCut.right ValidCut.regular ValidCut.originalRegular ValidCut.interior from Trefoil.SimultaneousCuts

/-- Every later private room misses each actual return at an earlier cut's event. -/
def SourceOrderedPrivateCuts {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R) : Prop :=
  ∀ i ∈ D.sites, ∀ j ∈ D.sites, i < j →
    ∀ b ∈ secantEvents K a (D.cut i).1 (D.cut i).2 L R,
      Disjoint (D.room j) (returnEdge K a b)

private theorem source_point_off_return (K : AnalyticKnot) {a j b : ℝ}
    (aj : a < j) (jb : j < b) (short : b < a+1) (regular : ¬contact K a b) :
    K.curve j ∉ returnEdge K a b := by
  rintro ⟨w,hw,eq⟩
  by_cases w0 : w = 0
  · subst w
    exact curve_distinct_short K jb (by linarith) (by simpa [edge] using eq)
  by_cases w1 : w = 1
  · subst w
    exact curve_distinct_short K aj (by linarith) (by simpa [edge] using eq.symm)
  apply regular
  refine ⟨j,⟨aj,jb⟩,1-w,⟨?_,?_⟩,?_⟩
  · exact sub_pos.mpr (lt_of_le_of_ne hw.2 w1)
  · linarith [lt_of_le_of_ne hw.1 (Ne.symm w0)]
  · calc
      _ = edge (K.curve b) (K.curve a) w := eq.symm
      _ = _ := by unfold edge; module

theorem localized_loss_with_source_ordered_private_cuts (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) (good : GoodPlaneAnchor K a) (ruling : ContactRuling K a t) :
    ∃ j∈physicalSites K a t, ∃ F : Event K, LocalizedLoss K a t j ε F ∧
      F.L=E.L ∧ F.R=E.R ∧ ExactPrivateCuts F.D ∧ CutEndpointPlanes F.D ∧ SourceOrderedPrivateCuts F.D := by
  classical
  obtain rfl : a=E.a := loc.anchor.symm
  let a := E.a
  let L := E.L
  let R := E.R
  let sites := E.D.sites
  let W := E.D.room
  have np := nonplanar_of_knotted K knotted
  have aL : a<L := E.times.1
  have Ra : R<a+1 := E.times.2.2.2.2.2
  obtain ⟨_,Lt,tR,_⟩ := loc.bracket
  have LR : L<R := Lt.trans tR
  have left := loc.before E.L ⟨le_rfl,Lt⟩
  have right := loc.after E.R ⟨tR,le_rfl⟩
  let ev (_ : ℝ) (x : (ℝ × ℝ) × Set Space) := secantEvents K a x.1.1 x.1.2 L R
  let plane (c : ℝ × ℝ) := ∃ G : GoodCut K, G.normal (K.curve a)=G.level ∧
    G.normal (K.curve c.1)=G.level ∧ G.normal (K.curve c.2)=G.level
  let valid (j : ℝ) (x : (ℝ × ℝ) × Set Space) :=
    ValidCut K a L R j x.2 x.1 ∧ plane x.1 ∧ IsOpen x.2 ∧ x.2 ⊆ W j
  let protect (_ : ℝ) (x : (ℝ × ℝ) × Set Space) (b : ℝ) :=
    b ∈ Icc L R → b ≠ t → Disjoint x.2 (returnEdge K a b)
  have choose (j : ℝ) (hj : j∈sites) (bad : Set ℝ) (finite : bad.Finite) :
      ∃ c, valid j c ∧ (ev j c).Finite ∧ Disjoint (ev j c) bad ∧ ∀ b ∈ bad, protect j c b := by
    have old := E.D.order j hj
    have aj : a<j := old.1.trans old.2.1
    have jL : j<L := old.2.2.1.trans old.2.2.2
    have inside : K.curve j∈W j := E.D.localArc j hj ⟨j,⟨old.2.1.le,old.2.2.1.le⟩,rfl⟩
    let relevant := bad ∩ {b | b ∈ Icc L R ∧ b ≠ t}
    let obstacle := ⋃ b ∈ relevant, returnEdge K a b
    have compactObstacle : IsCompact obstacle :=
      (finite.inter_of_left _).isCompact_biUnion (fun b _ =>
        isCompact_Icc.image (by unfold edge; fun_prop))
    have offObstacle : K.curve j ∉ obstacle := by
      intro hitAll
      obtain ⟨b,hb,hit⟩ := mem_iUnion₂.mp hitAll
      have reg : ¬contact K a b := by
        rcases lt_or_gt_of_ne hb.2.2 with lo | hi
        · exact (loc.before b ⟨hb.2.1.1,lo⟩).1
        · exact (loc.after b ⟨hi,hb.2.1.2⟩).1
      exact source_point_off_return K aj (jL.trans_le hb.2.1.1)
        (hb.2.1.2.trans_lt Ra) reg hit
    let U := W j ∩ obstacleᶜ
    have openU : IsOpen U := (E.D.openRoom j).inter compactObstacle.isClosed.isOpen_compl
    have inU : K.curve j ∈ U := ⟨inside,offObstacle⟩
    obtain ⟨d,dp,first⟩ := local_cut_protected K E.anchor aj jL (LR.trans Ra) left.1 openU inU
    obtain ⟨e,ep,last⟩ := local_cut_protected K E.anchor aj (jL.trans LR) Ra right.1 openU inU
    let δ := min d e
    have δp : 0<δ := lt_min dp ep
    let forbidden := (bad∩Icc L R)∪({L,t,R} : Set ℝ)
    have bounds {s : ℝ} (h : s∈forbidden) : s∈Icc L R := by
      rcases h with old|h|h|h
      · exact old.2
      · rw [show s=L from h]; exact left_mem_Icc.mpr LR.le
      · rw [show s=t from h]; exact ⟨Lt.le,tR.le⟩
      · rw [show s=R from h]; exact right_mem_Icc.mpr LR.le
    obtain ⟨l,hl,r,hr,G,ga,gl,gr,miss⟩ := good.choose_secant K np
      (max_lt aj (sub_lt_self _ δp)) (lt_min jL (lt_add_of_pos_right _ δp))
      ((finite.inter_of_left _).union (toFinite _))
      (fun s (hs : s∈forbidden) => curve_distinct_short K (aL.trans_le (bounds hs).1) ((bounds hs).2.trans_lt Ra))
    have al := (le_max_left ..).trans_lt hl.1
    have rL := hr.2.trans_le (min_le_left ..)
    have lr := hl.2.trans hr.1
    have dl : l∈ball j δ := by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right ..).trans_lt hl.1,hl.2.trans (lt_add_of_pos_right _ δp)⟩
    have dr : r∈ball j δ := by rw [Real.ball_eq_Ioo]; exact ⟨(sub_lt_self _ δp).trans hr.1,hr.2.trans_le (min_le_right ..)⟩
    have c₀ := first l (ball_subset_ball (min_le_left ..) dl) r (ball_subset_ball (min_le_left ..) dr) lr
    have c₁ := last l (ball_subset_ball (min_le_right ..) dl) r (ball_subset_ball (min_le_right ..) dr) lr
    have info (b) (hb : b∈ev j ((l,r),U)) := good_secant_event G al lr rL Ra ga gl gr hb
    have off {b} (hb : b∈ev j ((l,r),U)) : b∉forbidden := fun h => miss b h (info b hb).1
    have noT {b} (hb : b∈ev j ((l,r),U)) : b≠t := fun eq => off hb (eq ▸ (show t∈forbidden by simp [forbidden]))
    have validCut : ValidCut K a L R j U (l,r) := by
      refine ValidCut.mk ⟨al,hl.2,hr.1,rL⟩ c₀.1 c₀.2.1 c₁.2.2.2.2 c₀.2.2.1 c₁.2.2.1 (fun b hb => (info b hb).2) ?_ ?_
      · intro b hb
        rcases lt_or_gt_of_ne (noT hb) with low|high
        · exact (loc.before b ⟨hb.1.1,low⟩).1
        · exact (loc.after b ⟨high,hb.1.2⟩).1
      · intro b hb
        exact ⟨lt_of_le_of_ne hb.1.1 (fun eq => off hb (eq ▸ (show L∈forbidden by simp [forbidden]))),
          lt_of_le_of_ne hb.1.2 (fun eq => off hb (eq ▸ (show R∈forbidden by simp [forbidden])))⟩
    refine ⟨((l,r),U),⟨validCut,⟨G,ga,gl,gr⟩,openU,inter_subset_left⟩,?_,
      Set.disjoint_left.mpr (fun b hb badB => off hb (.inl ⟨badB,hb.1⟩)),?_⟩
    · exact (finite_plane_hits K np G.normal (fun z => G.transverse a ga (by rw [z]; rfl)) G.level L R).subset
        (fun b hb => ⟨hb.1,(info b hb).1⟩)
    · intro b hb bound different
      exact Set.disjoint_left.mpr (fun x hx hret =>
        hx.2 (mem_iUnion₂.mpr ⟨b,⟨hb,bound,different⟩,hret⟩))
  obtain ⟨choice,ok,apart,protects⟩ := Intrexagon.choose_source_ordered_events ev valid protect sites choose
  let c (j : ℝ) := (choice j).1
  let rooms (j : ℝ) := if j ∈ sites then (choice j).2 else W j
  have roomSub (j : ℝ) : rooms j ⊆ W j := by
    by_cases hj : j ∈ sites
    · simpa [rooms,hj] using (ok j hj).1.2.2.2
    · simp [rooms,hj]
  have openRooms (j : ℝ) : IsOpen (rooms j) := by
    by_cases hj : j ∈ sites
    · simpa [rooms,hj] using (ok j hj).1.2.2.1
    · simpa [rooms,hj] using E.D.openRoom j
  have roomsApart : (sites : Set ℝ).PairwiseDisjoint rooms := by
    intro j hj k hk ne
    exact (E.D.apart hj hk ne).mono (roomSub j) (roomSub k)
  have v (j) (hj : j∈sites) : ValidCut K a L R j (rooms j) (c j) := by
    simpa [rooms,hj,c] using (ok j hj).1.1
  have room (j) (hj : j∈sites) := And.intro (ValidCut.arc (v j hj)) (ValidCut.segment (v j hj))
  let D : ResolvedSweep K a L R := {
    sites := sites, cut := c, room := rooms, openRoom := openRooms, apart := roomsApart
    order := fun j hj => (ValidCut.order (v j hj)), localArc := fun j hj => (room j hj).1, localEdge := fun j hj => (room j hj).2
    clear := fun j hj => (ValidCut.clear (v j hj))
    left := install_cuts K sites c rooms roomsApart (fun j hj => ⟨(ValidCut.order (v j hj)).1.le,(ValidCut.order (v j hj)).2.2.2.le⟩) room (fun j hj => (ValidCut.left (v j hj)))
    right := install_cuts K sites c rooms roomsApart (fun j hj => ⟨(ValidCut.order (v j hj)).1.le,((ValidCut.order (v j hj)).2.2.2.trans LR).le⟩) room (fun j hj => (ValidCut.right (v j hj)))
    finiteEvents := fun j hj => (ok j hj).2, separateTimes := apart
    originalRegularAtEvents := fun j hj => (ValidCut.originalRegular (v j hj))
    interiorTimes := fun j hj => (ValidCut.interior (v j hj)), transverse := fun j hj => (ValidCut.regular (v j hj))
    retained := by
      intro s hs x hx w hw eq
      have event : contact K a s := ⟨x,hx,w,hw,eq⟩
      rcases lt_trichotomy s t with low|rfl|high
      · exact False.elim ((loc.before s ⟨hs.1,low⟩).1 event)
      · have hxS : x∈sites := (loc.sites x).mpr ⟨hx,w,hw,eq⟩
        exact ⟨x,hxS,(ValidCut.order (v x hxS)).2.1,(ValidCut.order (v x hxS)).2.2.1⟩
      · exact False.elim ((loc.after s ⟨high,hs.2⟩).1 event) }
  have exactCuts : ExactPrivateCuts D := by
    intro j hj
    obtain ⟨G,ga,gl,gr⟩ := (ok j hj).1.2.1
    refine ⟨G,?_⟩
    intro b hb
    obtain ⟨al,lj,jr,rL⟩ := D.order j hj
    have rb := rL.trans_le hb.1.1
    have short := hb.1.2.trans_lt Ra
    have lr := lj.trans jr
    obtain ⟨gb,tr⟩ := good_secant_event G al lr rL Ra ga gl gr hb
    obtain ⟨_,v,hv,w,hw,hit⟩ := hb
    exact ⟨⟨al,lr,rb,short⟩,⟨ga,gl,gr,gb⟩,⟨v,hv,w,hw,hit⟩,tr,
      simple_of_good_hits G al (by linarith) ga gl,simple_of_good_hits G rb (by linarith) gr gb,
      private_loops_disjoint G al lr rb short ga gl gr gb hv hw hit tr⟩
  have fan (b) (hb : b∈Icc L R) := ruling.fans b ⟨aL.trans_le hb.1,hb.2.trans_lt Ra⟩
  have interior : D.events⊆Ioo L R := by
    rintro b hb; obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp hb; exact D.interiorTimes j hj k
  obtain ⟨b,event,p,q,Lp,pb,bq,qR,isolate,yes,no⟩ := first_ordinary_loss LR D.family D.events_finite interior
    (fun b hb reg => D.regular_motion E.anchor Ra hb (fan b hb).some reg)
    (D.left.symm.trans left.2) (fun u => right.2 (D.right.trans u))
  let F : Event K := ⟨a,L,R,b,p,q,D,E.anchor,⟨aL,Lp,pb,bq,qR,Ra⟩,event,isolate,yes,no,
    D.punctured_motion E.anchor Ra event (fan b (Ioo_subset_Icc_self (interior event))).some⟩
  obtain ⟨j,hj,cross⟩ := mem_iUnion₂.mp event
  have reg := D.originalRegularAtEvents j hj _ cross
  have ct : contact K a t := ⟨i,(loc.sites i).mp loc.active.1⟩
  have bt : b≠t := fun eq => reg (eq.symm ▸ ct)
  refine ⟨j,(loc.sites j).mp hj,F,⟨rfl,loc.bracket,⟨bt,reg⟩,loc.before,loc.after,fun k => (roomSub k).trans (loc.support k),loc.sites,hj,cross⟩,rfl,rfl,exactCuts,?_,?_⟩
  · intro k hk
    obtain ⟨G,_,gl,gr⟩ := (ok k hk).1.2.1
    exact ⟨G,gl,gr⟩
  · intro j hj k hk jk s hs
    have st : s ≠ t := fun eq => (D.originalRegularAtEvents j hj s hs) (eq.symm ▸ ct)
    simpa [F,D,rooms,hk] using protects j hj k hk jk s hs hs.1 st

end
end Trefoil.OneHole.Extraction
