import TrexagonCompat
import Trefoil.AnchoredLossResolution

namespace Trefoil.OneHole.Extraction
open Set Metric Filter Tangle
open scoped Topology
noncomputable section
open private good_secant_event from Trefoil.AnchoredLossResolution
open private choose_disjoint_events install_cuts ValidCut ValidCut.mk ValidCut.order ValidCut.arc ValidCut.segment ValidCut.clear ValidCut.left ValidCut.right ValidCut.regular ValidCut.originalRegular ValidCut.interior from Trefoil.SimultaneousCuts
open private finite_physicalSites fixed_site_of_finite from PhysicalEventApproximation

noncomputable def ExactPrivateCuts {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R) : Prop :=
  ∀ j∈D.sites, ∃ G : GoodCut K, ∀ b∈secantEvents K a (D.cut j).1 (D.cut j).2 L R,
    PrivateCut K a (D.cut j).1 (D.cut j).2 b G

noncomputable def CutEndpointPlanes {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R) : Prop :=
  ∀ j ∈ D.sites, ∃ G : GoodCut K, G.normal (K.curve (D.cut j).1) = G.level ∧
    G.normal (K.curve (D.cut j).2) = G.level

theorem localized_loss_with_transverse_private_cuts (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) (good : GoodPlaneAnchor K a) (ruling : ContactRuling K a t) :
    ∃ j∈physicalSites K a t, ∃ F : Event K, LocalizedLoss K a t j ε F ∧
      F.L=E.L ∧ F.R=E.R ∧ ExactPrivateCuts F.D ∧ CutEndpointPlanes F.D := by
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
  let ev (_ : ℝ) (c : ℝ × ℝ) := secantEvents K a c.1 c.2 L R
  let plane (c : ℝ × ℝ) := ∃ G : GoodCut K, G.normal (K.curve a)=G.level ∧
    G.normal (K.curve c.1)=G.level ∧ G.normal (K.curve c.2)=G.level
  let valid (j : ℝ) (c : ℝ × ℝ) := ValidCut K a L R j (W j) c ∧ plane c
  have choose (j : ℝ) (hj : j∈sites) (bad : Set ℝ) (finite : bad.Finite) :
      ∃ c, valid j c ∧ (ev j c).Finite ∧ Disjoint (ev j c) bad := by
    have old := E.D.order j hj
    have aj : a<j := old.1.trans old.2.1
    have jL : j<L := old.2.2.1.trans old.2.2.2
    have inside : K.curve j∈W j := E.D.localArc j hj ⟨j,⟨old.2.1.le,old.2.2.1.le⟩,rfl⟩
    obtain ⟨d,dp,first⟩ := local_cut_protected K E.anchor aj jL (LR.trans Ra) left.1 (E.D.openRoom j) inside
    obtain ⟨e,ep,last⟩ := local_cut_protected K E.anchor aj (jL.trans LR) Ra right.1 (E.D.openRoom j) inside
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
    have info (b) (hb : b∈ev j (l,r)) := good_secant_event G al lr rL Ra ga gl gr hb
    have off {b} (hb : b∈ev j (l,r)) : b∉forbidden := fun h => miss b h (info b hb).1
    have noT {b} (hb : b∈ev j (l,r)) : b≠t := fun eq => off hb (eq ▸ (show t∈forbidden by simp [forbidden]))
    have validCut : ValidCut K a L R j (W j) (l,r) := by
      refine ValidCut.mk ⟨al,hl.2,hr.1,rL⟩ c₀.1 c₀.2.1 c₁.2.2.2.2 c₀.2.2.1 c₁.2.2.1 (fun b hb => (info b hb).2) ?_ ?_
      · intro b hb
        rcases lt_or_gt_of_ne (noT hb) with low|high
        · exact (loc.before b ⟨hb.1.1,low⟩).1
        · exact (loc.after b ⟨high,hb.1.2⟩).1
      · intro b hb
        exact ⟨lt_of_le_of_ne hb.1.1 (fun eq => off hb (eq ▸ (show L∈forbidden by simp [forbidden]))),
          lt_of_le_of_ne hb.1.2 (fun eq => off hb (eq ▸ (show R∈forbidden by simp [forbidden])))⟩
    refine ⟨(l,r),⟨validCut,G,ga,gl,gr⟩,?_,Set.disjoint_left.mpr (fun b hb badB => off hb (.inl ⟨badB,hb.1⟩))⟩
    exact (finite_plane_hits K np G.normal (fun z => G.transverse a ga (by rw [z]; rfl)) G.level L R).subset
      (fun b hb => ⟨hb.1,(info b hb).1⟩)
  obtain ⟨c,ok,apart⟩ := choose_disjoint_events ev valid sites choose
  have v (j) (hj : j∈sites) : ValidCut K a L R j (W j) (c j) := (ok j hj).1.1
  have room (j) (hj : j∈sites) := And.intro (ValidCut.arc (v j hj)) (ValidCut.segment (v j hj))
  let D : ResolvedSweep K a L R := {
    sites := sites, cut := c, room := W, openRoom := E.D.openRoom, apart := E.D.apart
    order := fun j hj => (ValidCut.order (v j hj)), localArc := fun j hj => (room j hj).1, localEdge := fun j hj => (room j hj).2
    clear := fun j hj => (ValidCut.clear (v j hj))
    left := install_cuts K sites c W E.D.apart (fun j hj => ⟨(ValidCut.order (v j hj)).1.le,(ValidCut.order (v j hj)).2.2.2.le⟩) room (fun j hj => (ValidCut.left (v j hj)))
    right := install_cuts K sites c W E.D.apart (fun j hj => ⟨(ValidCut.order (v j hj)).1.le,((ValidCut.order (v j hj)).2.2.2.trans LR).le⟩) room (fun j hj => (ValidCut.right (v j hj)))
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
    obtain ⟨G,ga,gl,gr⟩ := (ok j hj).1.2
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
  refine ⟨j,(loc.sites j).mp hj,F,⟨rfl,loc.bracket,⟨bt,reg⟩,loc.before,loc.after,loc.support,loc.sites,hj,cross⟩,rfl,rfl,exactCuts,?_⟩
  intro k hk
  obtain ⟨G,_,gl,gr⟩ := (ok k hk).1.2
  exact ⟨G,gl,gr⟩

theorem localized_loss_with_exact_private_cuts (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) (good : GoodPlaneAnchor K a) (ruling : ContactRuling K a t) :
    ∃ j∈physicalSites K a t, ∃ F : Event K, LocalizedLoss K a t j ε F ∧
      F.L=E.L ∧ F.R=E.R ∧ ExactPrivateCuts F.D := by
  obtain ⟨j,hj,F,loss,left,right,cuts,_⟩ := localized_loss_with_transverse_private_cuts K knotted loc good ruling
  exact ⟨j,hj,F,loss,left,right,cuts⟩

theorem fixed_site_with_transverse_private_cuts {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve))
    {a t i : ℝ} (all : LossAtAllScales K a t i) (good : GoodPlaneAnchor K a) (ruling : ContactRuling K a t) :
    ∃ j∈physicalSites K a t, ∀ ε>0, ∃ F : Event K, LocalizedLoss K a t j ε F ∧ ExactPrivateCuts F.D ∧ CutEndpointPlanes F.D := by
  apply fixed_site_of_finite (finite_physicalSites K a t)
    (P:=fun j ε => ∃ F : Event K, LocalizedLoss K a t j ε F ∧ ExactPrivateCuts F.D ∧ CutEndpointPlanes F.D) (fun _ _ _ le ⟨F,h,cut⟩ => ⟨F,h.mono le,cut⟩)
  intro ε ep
  obtain ⟨E,loc⟩ := all ε ep
  obtain ⟨j,hj,F,loss,_,_,exactCuts⟩ := localized_loss_with_transverse_private_cuts K knotted loc good ruling
  exact ⟨j,hj,F,loss,exactCuts⟩

theorem fixed_site_with_exact_private_cuts {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve))
    {a t i : ℝ} (all : LossAtAllScales K a t i) (good : GoodPlaneAnchor K a) (ruling : ContactRuling K a t) :
    ∃ j∈physicalSites K a t, ∀ ε>0, ∃ F : Event K, LocalizedLoss K a t j ε F ∧ ExactPrivateCuts F.D := by
  obtain ⟨j,hj,frequent⟩ := fixed_site_with_transverse_private_cuts knotted all good ruling
  refine ⟨j,hj,?_⟩
  intro ε pos
  obtain ⟨F,h,cuts,_⟩ := frequent ε pos
  exact ⟨F,h,cuts⟩

end
end Trefoil.OneHole.Extraction
