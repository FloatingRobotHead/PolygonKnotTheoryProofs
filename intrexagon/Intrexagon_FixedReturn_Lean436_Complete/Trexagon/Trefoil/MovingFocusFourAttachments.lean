import TrexagonCompat
import EventPrivateCuts
import Trefoil.RelativePrivateAttachments
import FocusCasesPhysicalTransfer
import Trefoil.CentralPrivateSmoothing
import FocusPhysicalSplitTransfer
import PhysicalCornerTransport
import MovingFocusPhysicalTransport
import FocusCasesOriginalFrame
import FocusCasesEventLabels

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section
open private stripWithSide_in_sector from RestoreSingleContact
open private strip_above from RestoreEndpointSectors
open private moving_heights from RestoreTransverseSite
open private opposite_sides_disjoint from TransferGeometry
open private reverse_open_edge closedArc_open_side from Trefoil.SingleSiteCornerSplit
open private lower_side attachment_abscissa from Trefoil.CentralPrivateSmoothing

variable {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def attachmentSectors : Set Space :=
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  ⋃ (g : ℝ) (h : ℝ) (_ : h<1),
    stripWithSide X (K.curve E.a) P g h ∪ stripWithSide X (K.curve E.b) Q g h

private theorem axis_coordinates :
    let V : Fin 3 → Space := ![deriv K.curve E.b,
      K.curve (E.D.cut C.i).2-K.curve (E.D.cut C.i).1,K.curve E.b-K.curve E.a]
    ∃ F : Fin 3 → Space →L[ℝ] ℝ, ∀ j i, F j (V i)=if i=j then 1 else 0 := by
  intro V
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have inLR : E.b∈Icc E.L E.R := ⟨(E.times.2.1.trans E.times.2.2.1).le,
    (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind : LinearIndependent ℝ V := E.D.transverse C.i C.site E.b ⟨inLR,C.v,hv,C.w,hw,C.crossing⟩
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let F (j : Fin 3) := LinearMap.toContinuousLinearMap (basis.coord j)
  refine ⟨F,?_⟩
  intro j i
  have bv : (basis : Fin 3 → Space)=V := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  rw [← bv]
  change basis.repr (basis i) j=_
  simp [Finsupp.single_apply,eq_comm]

theorem attachment_plane :
    ∃ (N : Space →L[ℝ] ℝ) (d : ℝ), N≠0 ∧ ∀ y∈C.attachmentSectors, N y=d := by
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let X := edge P Q C.v
  let V : Fin 3 → Space := ![deriv K.curve E.b,Q-P,B-A]
  obtain ⟨F,coord⟩ := C.axis_coordinates
  let N := F 0
  have nc := coord 0
  have neq : N≠0 := by
    intro eq
    have one : N (V 0)=1 := by simpa [N,V] using! nc 0
    simp [eq] at one
  have pq : N Q=N P := sub_eq_zero.mp (by simpa [V,map_sub] using! nc 1)
  have ab : N B=N A := sub_eq_zero.mp (by simpa [V,map_sub] using! nc 2)
  have edgeN (U W : Space) (j : ℝ) (same : N W=N U) : N (edge U W j)=N U := by
    simp only [edge,map_add,map_smul,smul_eq_mul,same]; ring
  have p : N X=N P := edgeN P Q _ pq
  have a : N X=N A := (congrArg N C.crossing).trans (edgeN A B _ ab)
  have side (U W : Space) (hu : N U=N X) (hw' : N W=N X)
      (g h : ℝ) (y : Space) (hy : y∈stripWithSide X U W g h) : N y=N X := by
    rcases hy with ⟨⟨k,x⟩,_,rfl⟩|⟨u,_,rfl⟩
    · simp [cornerArc,map_add,map_smul,map_sub,hu,hw']
    · exact (edgeN U W u (hw'.trans hu.symm)).trans hu
  refine ⟨N,N X,neq,?_⟩
  intro y hy
  obtain ⟨g,hh⟩ := mem_iUnion.mp hy
  obtain ⟨h,hh⟩ := mem_iUnion.mp hh
  obtain ⟨_,s⟩ := mem_iUnion.mp hh
  exact s.elim (side A P a.symm p.symm g h y)
    (side B Q (ab.trans a.symm) (pq.trans p.symm) g h y)

theorem outer_marks_off_sectors {s : ℝ}
    (endpoint : s=E.a ∨ s=(E.D.cut C.i).1 ∨ s=(E.D.cut C.i).2 ∨ s=E.b) :
    K.curve s∉C.attachmentSectors := by
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  let V : Fin 3 → Space := ![deriv K.curve E.b,Q-P,B-A]
  obtain ⟨F,coord⟩ := C.axis_coordinates
  let L := F 2
  let M := F 1
  have lab : L B-L A=1 := by simpa [L,V,map_sub] using! coord 2 2
  have lpq : L Q-L P=0 := by simpa [L,V,map_sub] using! coord 2 1
  have mab : M B-M A=0 := by simpa [M,V,map_sub] using! coord 1 2
  have mpq : M Q-M P=1 := by simpa [M,V,map_sub] using! coord 1 1
  have obs (N : Space →L[ℝ] ℝ) (T U : Space) (w : ℝ) :
      N (edge T U w)=N T+w*(N U-N T) := by simp only [edge,map_add,map_smul,smul_eq_mul]; ring
  have values (N : Space →L[ℝ] ℝ) : N X=N P+C.v*(N Q-N P) ∧ N X=N A+C.w*(N B-N A) :=
    ⟨obs _ _ _ _,(congrArg N C.crossing).trans (obs _ _ _ _)⟩
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  obtain ⟨lx,ly⟩ := values L
  obtain ⟨mx,my⟩ := values M
  rw [lab,mul_one] at ly
  rw [lpq,mul_zero,add_zero] at lx
  rw [mab,mul_zero,add_zero] at my
  rw [mpq,mul_one] at mx
  intro active
  obtain ⟨g,hh⟩ := mem_iUnion.mp active
  obtain ⟨h,hh⟩ := mem_iUnion.mp hh
  obtain ⟨lt,side⟩ := mem_iUnion.mp hh
  have aBounds : L A<L X ∧ L X<L B := ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have pBounds : M P<M X ∧ M X<M Q := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have first : L A<L (K.curve s) := by
    rcases side with hit|hit
    · exact strip_above L aBounds.1 le_rfl (by linarith only [aBounds.1,lx] : L A<L P) lt _ hit
    · exact strip_above L aBounds.1 (by linarith : L A≤L B)
        (by linarith only [aBounds.1,lx,lpq] : L A<L Q) lt _ hit
  have last : L (K.curve s)<L B := by
    have neg : (-L) B < (-L) (K.curve s) := by
      rcases side with hit|hit
      · apply strip_above (-L) (show (-L) B<(-L) X by simp only [ContinuousLinearMap.neg_apply]; linarith only [aBounds.2])
          (show (-L) B≤(-L) A by simp only [ContinuousLinearMap.neg_apply]; linarith only [lab])
          (show (-L) B<(-L) P by simp only [ContinuousLinearMap.neg_apply]; linarith only [aBounds.2,lx]) lt _ hit
      · apply strip_above (-L) (show (-L) B<(-L) X by simp only [ContinuousLinearMap.neg_apply]; linarith only [aBounds.2]) le_rfl
          (show (-L) B<(-L) Q by simp only [ContinuousLinearMap.neg_apply]; linarith only [aBounds.2,lx,lpq]) lt _ hit
    exact neg_lt_neg_iff.mp neg
  have middle : M (K.curve s)∈Ioo (M P) (M Q) := by
    rcases side with hit|hit
    · exact moving_heights M my.symm pBounds.1 pBounds.2
        (left_mem_Icc.mpr (by linarith only [mpq])) lt _ hit
    · exact moving_heights M (by linarith only [my,mab] : M B=M X) pBounds.1 pBounds.2
        (right_mem_Icc.mpr (by linarith only [mpq])) lt _ hit
  rcases endpoint with rfl|rfl|rfl|rfl
  · exact (lt_irrefl (L A)) first
  · exact (lt_irrefl (M P)) middle.1
  · exact (lt_irrefl (M Q)) middle.2
  · exact (lt_irrefl (L B)) last

private theorem corner_sets (X A P : Space) {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1)
    (hb : b∈Ioo (0:ℝ) 1) :
    cornerWithFeet X A P a b = unequalTruncatedCorner X A P a b := by
  rw [cornerWithFeet,unequalTruncatedCorner,Tangle.edge_interval _ _ ha.2.le,
    Tangle.edge_interval _ _ zero_le_one,Tangle.edge_interval _ _ hb.2.le]
  simp only [edge,sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add]
  rw [segment_symm ℝ A,segment_symm ℝ P]
  ext y; simp only [mem_union]; tauto

theorem event_four_attachment_motion
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    {R : Set Space} (closed : IsClosed R) (kept : C.centralEditedExterior ⊆ R)
    (clear : Disjoint C.attachmentSectors R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ y, H 0 y=y) ∧ (∀ t y, y∈R → H t y=y) ∧
      (∀ e, H 1 '' C.centralPrivateTrace e = C.componentTrace E.b e) ∧
      ∀ e u, H 1 (C.privateAttachment ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)) e u)
        = C.endCap E.b (face e) u := by
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let X := edge P Q C.v
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have inLR : E.b∈Icc E.L E.R := ⟨(E.times.2.1.trans E.times.2.2.1).le,
    (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind := E.D.transverse C.i C.site E.b ⟨inLR,C.v,hv,C.w,hw,C.crossing⟩
  obtain ⟨ha,hb,hc,hd⟩ := C.central_ray_fractions
  have prof {u v : ℝ} (hu : u∈Ioo (0:ℝ) 1) (hv' : v∈Ioo (0:ℝ) 1) (x : ℝ) :
      bridgeHeight u v x ∈ Ioc (0:ℝ) 1 :=
    let h := bridgeHeight_mem (show u∈Icc (min u v) 1 from ⟨min_le_left ..,hu.2.le⟩)
      (show v∈Icc (min u v) 1 from ⟨min_le_right ..,hv'.2.le⟩) x
    ⟨(lt_min hu.1 hv'.1).trans_le h.1,h.2⟩
  obtain ⟨F,cf,ci,fz,fix,m₀,m₁⟩ := labelled_terminal_bridge_motion X A B P Q _ hv hw rfl C.crossing ind
    _ _ (continuous_bridgeHeight ..) (continuous_bridgeHeight ..) (prof ha hb) (prof hc hd)
    closed (fun g h lt => clear.mono_left (fun y hy => mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,hy⟩⟩⟩))
  obtain ⟨im₀,cap₀⟩ := lower_side ha hb (F 1) m₀
  obtain ⟨im₁,cap₁⟩ := lower_side hc hd (F 1) m₁
  have fixedSet (S : Set Space) (sub : S⊆C.centralEditedExterior) : F 1 '' S=S := by
    simpa using! (image_congr (g := id) (fun x hx => fix 1 x (kept (sub hx))) : F 1 '' S=id '' S)
  refine ⟨F,cf,ci,fz,fix,?_,?_⟩
  · intro e
    cases e
    · change F 1 '' (E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪ edge A P '' Icc 0 1)=_
      rw [image_union,fixedSet _ subset_union_left,im₀,corner_sets _ _ _ ha hb,C.central_componentTrace_early caps]
    · change F 1 '' (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪ edge B Q '' Icc 0 1)=_
      rw [image_union,fixedSet _ subset_union_right,im₁,corner_sets _ _ _ hc hd,C.central_componentTrace_late caps]
  · intro e u
    obtain ⟨_,pf,af,qf,bf⟩ := C.central_attachment_fractions
    have foot := C.cutTime_point (u:=C.fixedMark E.b (face e)) (Ioo_subset_Icc_self ((C.marks.self_of_nhds (face e)).1))
    rw [caps,sourceFoot,foot]
    cases e
    · rw [pf,af]; exact cap₀ u
    · rw [qf,bf]; exact cap₁ u

noncomputable def FourAttachmentMotion (p : Marks) (M : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x,H 0 x=x) ∧ (∀ t x, x∈M → H t x=x) ∧
        H 1 '' multiShortcut K p.1.1 p.1.2 (E.D.earlierSites C.i) E.D.cut=C.componentTrace E.b false ∧
        H 1 '' multiShortcut K p.2.1 p.2.2 (E.D.laterSites C.i) E.D.cut=C.componentTrace E.b true ∧
        ∀ e u, H 1 (C.privateAttachment p e u)=C.endCap E.b (face e) u

theorem nearby_private_four_attachment_motion
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (ls : simpleClosure K E.a (E.D.cut C.i).1) (rs : simpleClosure K (E.D.cut C.i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b))
    {M : Set Space} (closedM : IsClosed M)
    (lc : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1) M)
    (rc : Disjoint (edge (K.curve (E.D.cut C.i).2) (K.curve E.b) '' Icc 0 1) M)
    (editSupport : ∀ j∈E.D.sites, j≠C.i → cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j) ⊆ M)
    (clear : Disjoint C.attachmentSectors (C.centralRemainder ∪ M)) :
    ∀ᶠ p : Marks in 𝓝 (PhysicalWall.eventMarks E C.i), ∀ G : GoodCut K,
      PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G →
      C.FourAttachmentMotion p M := by
  obtain ⟨F,cf,ci,fz,keep,images,marks⟩ := C.event_four_attachment_motion caps
    (C.centralRemainder_compact.isClosed.union closedM)
    ((union_subset C.early_source_in_remainder C.late_source_in_remainder).trans subset_union_left) clear
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have Lb := E.times.2.1.trans E.times.2.2.1
  have rb := rL.trans Lb
  have short := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  have near := nearby_four_marks_relative E.nonplanar al (li.trans ir) rb short ls rs apart closedM lc rc
  have inner (Fj : Finset ℝ) (a b : ℝ) (bounds : ∀ j∈Fj, a<(E.D.cut j).1 ∧ (E.D.cut j).2<b) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), ∀ j∈Fj, p.1<(E.D.cut j).1 ∧ (E.D.cut j).2<p.2 := by
    apply Fj.eventually_all.mpr
    intro j hj
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), p.1<(E.D.cut j).1 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (bounds j hj).1
    have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), (E.D.cut j).2<p.2 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (bounds j hj).2
    exact h₁.and h₂
  have left := E.D.earlierSites_cut_bounds C.site
  have right := E.D.laterSites_cut_bounds C.site Lb.le
  let z : Marks := ((E.a,l),(r,E.b))
  have early := (continuous_fst.continuousAt (x:=z)) (inner _ _ _ left)
  have late := (continuous_snd.continuousAt (x:=z)) (inner _ _ _ right)
  filter_upwards [near,early,late] with p motion inL inR
  intro G cut
  obtain ⟨J,cj,ij,jz,jL,jR,chL,chR,jfix⟩ := motion cut.firstSimple cut.secondSimple
  have earlier := FocusCases.multiShortcut_image_of_fixed_cuts al (by linarith [li,ir,rb]) ls
    cut.order.1 (by linarith [cut.order.2.1,cut.order.2.2.1,cut.order.2.2.2]) cut.firstSimple
    _ _ left inL (J 1) jL (fun j hj x hx =>
      jfix 1 x (editSupport j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2.ne hx))
  have later := FocusCases.multiShortcut_image_of_fixed_cuts rb (by linarith [al,li,ir]) rs
    cut.order.2.2.1 (by linarith [cut.order.1,cut.order.2.1,cut.order.2.2.2]) cut.secondSimple
    _ _ right inR (J 1) jR (fun j hj x hx =>
      jfix 1 x (editSupport j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2.ne' hx))
  rw [←C.centralPrivateTrace_early_eq_multiShortcut] at earlier
  rw [←C.centralPrivateTrace_late_eq_multiShortcut] at later
  let H (t : Time) := (J t).symm.trans (F t)
  refine ⟨H,cf.comp (continuous_fst.prodMk ij),cj.comp (continuous_fst.prodMk ci),?_,?_,?_,?_,?_⟩
  · intro x
    change F 0 ((J 0).symm x)=x
    rw [fz]; exact (J 0).symm_apply_eq.mpr (jz x).symm
  · intro t x hx
    change F t ((J t).symm x)=x
    exact (congrArg (F t) (show (J t).symm x=x from (J t).symm_apply_eq.mpr (jfix t x hx).symm)).trans (keep t x (Or.inr hx))
  · rw [←earlier,image_image]; simpa [H] using! images false
  · rw [←later,image_image]; simpa [H] using! images true
  · intro e u
    apply Eq.trans _ (marks e u)
    apply congrArg (F 1)
    apply (J 1).symm_apply_eq.mpr
    have unit {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
        (1+(-(u:ℝ)*a+(1-u.val)*b))/2 ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [(attachment_abscissa ha hb u).1],by linarith [(attachment_abscissa ha hb u).2]⟩
    obtain ⟨ha,hb,hc,hd⟩ := C.central_ray_fractions
    cases e
    · exact (chL _ (unit ha hb)).symm
    · let k := (1+(-(u:ℝ)*(C.radius/(1-C.w))+(1-u.val)*(C.radius/(1-C.v))))/2
      have hk : k∈Icc (0:ℝ) 1 := unit hc hd
      have h := chR (1-k) ⟨by linarith [hk.2],by linarith [hk.1]⟩
      simp only [EndpointBall.revEdge] at h
      exact h.symm

noncomputable def attachmentExterior : Set Space :=
  (K.curve '' Icc E.a (E.D.cut C.i).1 ∪ K.curve '' Icc (E.D.cut C.i).2 E.b) ∪ spectatorEdges E.D C.i

noncomputable def spectatorSupport : Set Space :=
  ⋃ j∈((E.D.sites.erase C.i : Finset ℝ) : Set ℝ), cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j)

private theorem spectator_cut_inside_blocks {j} (hj : j∈E.D.sites.erase C.i) :
      Icc (E.D.cut j).1 (E.D.cut j).2 ⊆ Ioo E.a (E.D.cut C.i).1 ∪ Ioo (E.D.cut C.i).2 E.b := by
    have Lb := E.times.2.1.trans E.times.2.2.1
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    intro s hs
    rcases lt_or_gt_of_ne ne with ji|ij
    · exact Or.inl ⟨(E.D.order j mem).1.trans_le hs.1,hs.2.trans_lt (E.D.cut_interval_order mem C.site ji)⟩
    · exact Or.inr ⟨(E.D.cut_interval_order C.site mem ij).trans_le hs.1,
        hs.2.trans_lt ((E.D.order j mem).2.2.2.trans Lb)⟩

private theorem source_point_off_cut {j s : ℝ} (hj : j∈E.D.sites) (sI : s∈Icc E.a E.b)
    (off : s∉Icc (E.D.cut j).1 (E.D.cut j).2) :
    K.curve s∉cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j) := by
  obtain ⟨al,lj,jr,rL⟩ := E.D.order j hj
  have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
  have bR := E.times.2.2.2.1.trans E.times.2.2.2.2.1
  have short := bR.trans E.times.2.2.2.2.2
  have miss (k) (hk : k∈Icc (E.D.cut j).1 (E.D.cut j).2) : K.curve k≠K.curve s := by
    rcases lt_trichotomy s k with lt|eq|gt
    · exact curve_distinct_short K lt (by linarith [hk.2,sI.1])
    · exact (off (eq ▸ hk)).elim
    · exact (curve_distinct_short K gt (by linarith [hk.1,sI.2])).symm
  rintro (⟨k,hk,hit⟩|⟨u,hu,hit⟩)
  · exact miss k hk hit
  · rcases hu.1.eq_or_lt with z|pos
    · exact miss _ (left_mem_Icc.mpr (lj.trans jr).le) (by simpa [←z,edge] using! hit)
    rcases hu.2.eq_or_lt with z|lt
    · exact miss _ (right_mem_Icc.mpr (lj.trans jr).le) (by simpa [z,edge] using! hit)
    apply disjoint_left.mp (E.D.clear j hj) ⟨u,⟨pos,lt⟩,hit⟩
    rcases le_or_gt s (E.D.cut j).1 with low|high
    · exact Or.inl ⟨s,⟨sI.1,low⟩,rfl⟩
    · exact Or.inr ⟨s,⟨(not_le.mp (fun le => off ⟨high.le,le⟩)).le,sI.2.trans bR.le⟩,rfl⟩

private theorem sector_compact (X U V : Space) : IsCompact (sector X U V) := by
  have eq : sector X U V =
      (fun q : ℝ × ℝ => cornerArc X U V q.1 q.2) '' (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := by
    ext z
    constructor
    · intro hz
      obtain ⟨h,hh,x,hx,rfl⟩ := mem_iUnion₂.mp hz
      exact ⟨(h,x),⟨hh,hx⟩,rfl⟩
    · rintro ⟨⟨h,x⟩,⟨hh,hx⟩,rfl⟩
      exact mem_iUnion₂.mpr ⟨h,hh,x,hx,rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).image (by unfold cornerArc; fun_prop)

private theorem sector_cases {X U V y : Space} (mem : y∈sector X U V) :
    y=U ∨ y=V ∨ ∃ g h : ℝ, h<1 ∧ y∈stripWithSide X U V g h := by
  obtain ⟨h,hh,x,hx,rfl⟩ := mem_iUnion₂.mp mem
  let k := max |x| h
  have xk : |x|≤k := le_max_left ..
  have k1 : k≤1 := max_le (abs_le.mpr hx) hh.2
  have same : cornerArc X U V h x=cornerArc X U V k x := by
    simp only [cornerArc,max_eq_right xk]; rfl
  rw [same]
  rcases k1.lt_or_eq with small|eq
  · exact Or.inr (Or.inr ⟨k,k,small,Or.inl ⟨(k,x),⟨⟨⟨le_rfl,le_rfl⟩,hx⟩,xk⟩,rfl⟩⟩)
  rw [eq,corner_straight X U V hx]
  rcases hx.1.eq_or_lt with lo|lo
  · left; rw [←lo]; simp [edge]
  rcases hx.2.eq_or_lt with hi|hi
  · right; left; rw [hi]; norm_num [edge]
  exact Or.inr (Or.inr ⟨0,0,zero_lt_one,Or.inr ⟨_,⟨by linarith,by linarith⟩,rfl⟩⟩)

theorem nearby_motion_fixing_spectator_neighborhood
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (clear : Disjoint C.attachmentSectors C.attachmentExterior) :
    ∃ δ>0, ∀ᶠ p : Marks in 𝓝 (PhysicalWall.eventMarks E C.i), ∀ G : GoodCut K,
      PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G → C.FourAttachmentMotion p (cthickening δ C.spectatorSupport) := by
  let i := C.i
  let l := (E.D.cut i).1
  let r := (E.D.cut i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve l
  let Q := K.curve r
  let S := K.curve '' Icc E.a l
  let T := K.curve '' Icc r E.b
  obtain ⟨al,li,ir,rL⟩ := E.D.order i C.site
  have lr : l<r := li.trans ir
  have Lb := E.times.2.1.trans E.times.2.2.1
  have rb : r<E.b := rL.trans Lb
  have ab : E.a<E.b := al.trans (lr.trans rb)
  have turn := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  have support : C.spectatorSupport ⊆ C.attachmentExterior := by
    intro x hx
    obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp hx
    rcases hit with ⟨s,hs,rfl⟩|chord
    · rcases C.spectator_cut_inside_blocks hj hs with h|h
      · exact Or.inl (Or.inl ⟨s,Ioo_subset_Icc_self h,rfl⟩)
      · exact Or.inl (Or.inr ⟨s,Ioo_subset_Icc_self h,rfl⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,chord⟩)
  have compact : IsCompact C.spectatorSupport := by
    apply (E.D.sites.erase i).finite_toSet.isCompact_biUnion
    intro j _
    exact (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
      (isCompact_Icc.image (show Continuous (edge _ _) by unfold edge; fun_prop))
  have outside (s) (hs : s∈Icc E.a E.b) (endpt : s=E.a ∨ s=l ∨ s=r ∨ s=E.b) :
      K.curve s∉C.spectatorSupport := by
    intro hit
    obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp hit
    apply source_point_off_cut (Finset.mem_erase.mp hj).2 hs _ mem
    intro h
    rcases C.spectator_cut_inside_blocks hj h with h|h <;>
      rcases endpt with eq|eq|eq|eq <;> linarith [h.1,h.2]
  have leftOp : edge A P '' Ioo 0 1 ⊆ C.attachmentSectors := fun x hx =>
    mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨zero_lt_one,Or.inl (Or.inr hx)⟩⟩⟩
  have rightOp : edge B Q '' Ioo 0 1 ⊆ C.attachmentSectors := fun x hx =>
    mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨zero_lt_one,Or.inr (Or.inr hx)⟩⟩⟩
  have early : Disjoint (edge P A '' Ioo 0 1) (S∪T) :=
    clear.mono ((reverse_open_edge A P).trans leftOp) subset_union_left
  have late : Disjoint (edge B Q '' Ioo 0 1) (S∪T) := clear.mono rightOp subset_union_left
  have arcs : Disjoint S T := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,eq⟩
    exact curve_distinct_short K (hs.2.trans_lt (lr.trans_le hu.1)) (by linarith [hs.1,hu.2]) eq
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have inLR : E.b∈Icc E.L E.R := ⟨Lb.le,(E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind := E.D.transverse i C.site E.b ⟨inLR,C.v,hv,C.w,hw,C.crossing⟩
  have sides := (opposite_sides_disjoint hv hw C.crossing ind).mono
    (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)
  have apart : Disjoint (closedArc K E.a l) (closedArc K r E.b) := by
    rw [closedArc_open_side K al.le,closedArc_open_side K rb.le]
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨arcs,(late.mono_right subset_union_left).symm⟩,
      disjoint_union_right.mpr ⟨early.mono_right subset_union_right,sides⟩⟩
  have full (U V : Space) (u : U∉C.spectatorSupport) (v : V∉C.spectatorSupport)
      (openEdge : edge U V '' Ioo 0 1 ⊆ C.attachmentSectors) :
      Disjoint (edge U V '' Icc 0 1) C.spectatorSupport := by
    apply disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩
    rcases hq.1.eq_or_lt with z|qpos
    · simpa [←z,edge] using! u
    rcases hq.2.eq_or_lt with z|qsmall
    · simpa [z,edge] using! v
    exact disjoint_left.mp (clear.mono_right support) (openEdge ⟨q,⟨qpos,qsmall⟩,rfl⟩)
  have rem : C.centralRemainder ⊆ C.attachmentExterior := by
    rintro x (⟨s,hs,rfl⟩|chord)
    · rcases le_or_gt s l with low|high
      · exact Or.inl (Or.inl ⟨s,⟨hs.1.1,low⟩,rfl⟩)
      · exact Or.inl (Or.inr ⟨s,⟨le_of_not_gt (fun lt => hs.2 i C.site ⟨high,lt⟩),hs.1.2⟩,rfl⟩)
    · exact Or.inr chord
  let X := edge P Q C.v
  let sides := (edge A P '' Icc 0 1) ∪ (edge Q B '' Icc 0 1)
  let triangles := sector X A P ∪ sector X B Q
  have sweep : C.attachmentSectors⊆triangles := by
    intro y hy
    obtain ⟨g,hh⟩ := mem_iUnion.mp hy
    obtain ⟨h,hh⟩ := mem_iUnion.mp hh
    obtain ⟨lt,hit⟩ := mem_iUnion.mp hh
    exact hit.imp (fun m => stripWithSide_in_sector lt m) (fun m => stripWithSide_in_sector lt m)
  have aFree := outside E.a ⟨le_rfl,ab.le⟩ (.inl rfl)
  have pFree := outside l ⟨al.le,(lr.trans rb).le⟩ (.inr (.inl rfl))
  have qFree := outside r ⟨(al.trans lr).le,rb.le⟩ (.inr (.inr (.inl rfl)))
  have bFree := outside E.b ⟨ab.le,le_rfl⟩ (.inr (.inr (.inr rfl)))
  have barrier : Disjoint (triangles ∪ sides) C.spectatorSupport := by
    apply disjoint_union_left.mpr
    constructor
    · apply disjoint_left.mpr
      intro y hy
      have avoid {U V : Space} (u : U∉C.spectatorSupport) (v : V∉C.spectatorSupport)
          (incl : ∀ g h : ℝ, h<1 → stripWithSide X U V g h ⊆ C.attachmentSectors)
          (hy : y∈sector X U V) : y∉C.spectatorSupport := by
        rcases sector_cases hy with rfl|rfl|⟨g,h,lt,hit⟩
        · exact u
        · exact v
        · exact disjoint_left.mp (clear.mono_right support) (incl g h lt hit)
      rcases hy with m|m
      · exact avoid aFree pFree (fun g h lt _ hit =>
          mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,Or.inl hit⟩⟩⟩) m
      · exact avoid bFree qFree (fun g h lt _ hit =>
          mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,Or.inr hit⟩⟩⟩) m
    · exact disjoint_union_left.mpr ⟨full A P aFree pFree leftOp,
        full Q B qFree bFree ((reverse_open_edge B Q).trans rightOp)⟩
  have compactSide (U V : Space) : IsCompact (edge U V '' Icc 0 1) :=
    isCompact_Icc.image (by unfold edge; fun_prop)
  have compactBarrier : IsCompact (triangles ∪ sides) :=
    ((sector_compact X A P).union (sector_compact X B Q)).union
      ((compactSide A P).union (compactSide Q B))
  obtain ⟨δ,pos,tube⟩ := compact.exists_cthickening_subset_open
    compactBarrier.isClosed.isOpen_compl barrier.symm.subset_compl_right
  have clearTube : Disjoint (triangles ∪ sides) (cthickening δ C.spectatorSupport) :=
    disjoint_left.mpr (fun _ here there => tube there here)
  refine ⟨δ,pos,?_⟩
  apply C.nearby_private_four_attachment_motion caps (early.mono_right subset_union_left)
    (late.mono_right subset_union_right) apart isClosed_cthickening
  · exact clearTube.mono_left (subset_union_of_subset_right subset_union_left _)
  · exact clearTube.mono_left (subset_union_of_subset_right subset_union_right _)
  · intro j hj ne x hx
    exact self_subset_cthickening _ (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,hx⟩)
  · exact disjoint_union_right.mpr ⟨clear.mono_right rem,
      clearTube.mono_left (sweep.trans subset_union_left)⟩

theorem nearby_motion_of_sector_clearance
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (clear : Disjoint C.attachmentSectors C.attachmentExterior) :
    ∀ᶠ p : Marks in 𝓝 (PhysicalWall.eventMarks E C.i), ∀ G : GoodCut K,
      PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G → C.FourAttachmentMotion p C.spectatorSupport := by
  obtain ⟨δ,_,moves⟩ := C.nearby_motion_fixing_spectator_neighborhood caps clear
  filter_upwards [moves] with p atCut
  intro G cut
  obtain ⟨H,cf,ci,h0,fix,early,late,marks⟩ := atCut G cut
  exact ⟨H,cf,ci,h0,fun t x hx => fix t x (self_subset_cthickening _ hx),early,late,marks⟩

noncomputable def planeEdgeClear (N : Space →L[ℝ] ℝ) (d : ℝ) (S : Set Space) (U V : Space) : Prop :=
  if N V=N U then N U=d → Disjoint S (edge U V '' Icc (0:ℝ) 1)
  else let q := (d-N U)/(N V-N U)
       q∈Icc (0:ℝ) 1 → edge U V q∉S

private theorem planeEdgeClear_iff (N : Space →L[ℝ] ℝ) (d : ℝ) (S : Set Space) (U V : Space)
    (plane : ∀ y∈S,N y=d) :
    planeEdgeClear N d S U V ↔ Disjoint S (edge U V '' Icc (0:ℝ) 1) := by
  have affine (q : ℝ) : N (edge U V q)=N U+q*(N V-N U) := by
    simp only [edge,map_add,map_smul,smul_eq_mul]; ring
  by_cases same : N V=N U
  · simp only [planeEdgeClear,if_pos same]
    refine ⟨fun h => disjoint_left.mpr ?_,fun h _ => h⟩
    rintro _ active ⟨q,hq,rfl⟩
    have eq := plane _ active
    rw [affine,same,sub_self,mul_zero,add_zero] at eq
    exact disjoint_left.mp (h eq) active ⟨q,hq,rfl⟩
  · simp only [planeEdgeClear,if_neg same]
    constructor
    · intro h
      apply disjoint_left.mpr
      rintro _ active ⟨q,hq,rfl⟩
      have eq := plane _ active
      rw [affine] at eq
      have param : q=(d-N U)/(N V-N U) := (eq_div_iff (sub_ne_zero.mpr same)).mpr (by linarith)
      exact h (param ▸ hq) (param ▸ active)
    · intro h hq active
      exact disjoint_left.mp h active ⟨_,hq,rfl⟩

private theorem plane_hit_on_arc (N : Space →L[ℝ] ℝ) {l r d : ℝ} (lr : l≤r)
    {y : Space} (chord : y∈cutEdge K (l,r)) (hit : N y=d) :
    ∃ s∈Icc l r, N (K.curve s)=d := by
  obtain ⟨u,hu,rfl⟩ := chord
  let f (s : ℝ) := N (K.curve s)
  have continuousF : Continuous f := N.continuous.comp (K.analytic.contDiff (n:=1)).continuous
  have eq : d=(1-u)*f l+u*f r := by
    simpa [cutEdge,edge,map_add,map_smul,f] using! hit.symm
  rcases le_total (f l) (f r) with le|le
  · apply intermediate_value_Icc lr continuousF.continuousOn
    constructor <;> nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr le)]
  · apply intermediate_value_Icc' lr continuousF.continuousOn
    constructor <;> nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr le)]

theorem attachment_plane_clearance_test :
    ∃ (N : Space →L[ℝ] ℝ) (d : ℝ) (hits : Finset ℝ), N≠0 ∧ (∀ y∈C.attachmentSectors, N y=d) ∧
      (∀ s, s∈hits ↔
        (s∈Ioo E.a (E.D.cut C.i).1 ∨ s∈Ioo (E.D.cut C.i).2 E.b) ∧ N (K.curve s)=d) ∧
      (Disjoint C.attachmentSectors C.attachmentExterior ↔
        (∀ s∈hits, K.curve s∉C.attachmentSectors) ∧
        ∀ j∈E.D.sites.erase C.i, (∃ s∈hits, s∈Icc (E.D.cut j).1 (E.D.cut j).2) →
          planeEdgeClear N d C.attachmentSectors
          (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2)) := by
  classical
  obtain ⟨N,d,nn,plane⟩ := C.attachment_plane
  let I := Ioo E.a (E.D.cut C.i).1 ∪ Ioo (E.D.cut C.i).2 E.b
  let S := {s ∈ I | N (K.curve s)=d}
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have Lb := E.times.2.1.trans E.times.2.2.1
  have fin : S.Finite := (finite_plane_hits K E.nonplanar N nn d E.a E.b).subset (by
    intro s hs
    refine ⟨?_,hs.2⟩
    rcases hs.1 with h|h
    · exact ⟨h.1.le, (h.2.trans (li.trans (ir.trans (rL.trans Lb)))).le⟩
    · exact ⟨((al.trans (li.trans ir)).trans h.1).le,h.2.le⟩)
  refine ⟨N,d,fin.toFinset,nn,plane,fun s => fin.mem_toFinset,?_⟩
  constructor
  · intro clear
    constructor
    · intro s hs active
      apply disjoint_left.mp clear active
      rcases (fin.mem_toFinset.mp hs).1 with h|h
      · exact Or.inl (Or.inl ⟨s,Ioo_subset_Icc_self h,rfl⟩)
      · exact Or.inl (Or.inr ⟨s,Ioo_subset_Icc_self h,rfl⟩)
    · intro j hj _
      apply (planeEdgeClear_iff _ _ _ _ _ plane).mpr
      exact clear.mono_right (fun y hy => Or.inr (mem_iUnion₂.mpr ⟨j,hj,hy⟩))
  · rintro ⟨source,spect⟩
    apply disjoint_left.mpr
    rintro y active ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|h)
    · rcases hs.1.eq_or_lt with e|lo
      · exact C.outer_marks_off_sectors (Or.inl e.symm) active
      rcases hs.2.eq_or_lt with e|hi
      · exact C.outer_marks_off_sectors (Or.inr (Or.inl e)) active
      exact source s (fin.mem_toFinset.mpr ⟨Or.inl ⟨lo,hi⟩,plane _ active⟩) active
    · rcases hs.1.eq_or_lt with e|lo
      · exact C.outer_marks_off_sectors (Or.inr (Or.inr (Or.inl e.symm))) active
      rcases hs.2.eq_or_lt with e|hi
      · exact C.outer_marks_off_sectors (Or.inr (Or.inr (Or.inr e))) active
      exact source s (fin.mem_toFinset.mpr ⟨Or.inr ⟨lo,hi⟩,plane _ active⟩) active
    · obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp h
      have ord := E.D.order j (Finset.mem_erase.mp hj).2
      obtain ⟨s,hs,eq⟩ := plane_hit_on_arc N (ord.2.1.trans ord.2.2.1).le hit (plane _ active)
      have atSite : s∈fin.toFinset := fin.mem_toFinset.mpr
        ⟨C.spectator_cut_inside_blocks hj hs,eq⟩
      exact disjoint_left.mp ((planeEdgeClear_iff _ _ _ _ _ plane).mp
        (spect j hj ⟨s,atSite,hs⟩)) active hit

theorem clearance_if_no_extra_plane_hits :
    ∃ (N : Space →L[ℝ] ℝ) (d : ℝ), N≠0 ∧ (∀ y∈C.attachmentSectors, N y=d) ∧
      ((∀ s, s∈Ioo E.a (E.D.cut C.i).1 ∨ s∈Ioo (E.D.cut C.i).2 E.b →
          N (K.curve s)≠d) → Disjoint C.attachmentSectors C.attachmentExterior) := by
  obtain ⟨N,d,hits,nn,plane,atPlane,test⟩ := C.attachment_plane_clearance_test
  refine ⟨N,d,nn,plane,?_⟩
  intro noExtra
  have noHit (s) (hs : s∈hits) : False :=
    let h := (atPlane s).mp hs
    noExtra s h.1 h.2
  exact test.mpr ⟨fun s hs => (noHit s hs).elim,fun _ _ ⟨s,hs,_⟩ => (noHit s hs).elim⟩

theorem physical_split_of_sector_clearance
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (clear : Disjoint C.attachmentSectors C.attachmentExterior)
    (splits : ∃ᶠ p : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧
      PhysicalWall.EverySpectatorEditSplits K C.i E p) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨p,⟨⟨G,cut⟩,split⟩,moves⟩ :=
    (splits.and_eventually (C.nearby_motion_of_sector_clearance caps clear)).exists
  obtain ⟨H,_,_,_,_,first,last,_⟩ := moves G cut
  exact (MovingFocus.sphereSeparated_iff_of_labelled_images (H 1) last first).mp
    (split (E.D.laterSites C.i) (E.D.earlierSites C.i)
      (fun _ hj => Finset.mem_filter.mp hj) (fun _ hj => Finset.mem_filter.mp hj))

end
end Trefoil.Tangle.MarkedCrossingChart

namespace Trefoil.FocusCases
open Set Filter Metric OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
open private fixed_event_protected_splittings_of_aligned from FocusCasesSplitting

theorem localized_four_attachment_comparison {K : AnalyticKnot} {a t i : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    (aligned : Aligned (source K a t) (axis K a t)) (site : i∈physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t i ρ E ∧ C.i=i ∧ dist (eventMarks E i) ((a,i),(i,t))<ρ ∧
      (Disjoint C.attachmentSectors C.attachmentExterior →
        (∃ δ>0, ∃ᶠ p : Marks in 𝓝 (eventMarks E i), ∃ G : GoodCut K,
          PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧ EverySpectatorEditSplits K i E p ∧
          C.FourAttachmentMotion p (cthickening δ C.spectatorSupport)) ∧
        SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false)) := by
  obtain ⟨_,_,_,eps,_,supply⟩ :=
    fixed_event_protected_splittings_of_aligned ha ht exposed knotted noHex aligned site windows
  intro ρ pos
  obtain ⟨E,loc,marks,again⟩ := supply ρ pos
  have anchor : E.a = a := loc.anchor
  obtain ⟨C,caps⟩ := exposed_event_straight_caps E (anchor.symm ▸ exposed)
  have active := C.active_site_eq loc
  refine ⟨E,C,loc.mono (min_le_left ..),active,marks,?_⟩
  subst i
  intro clear
  have splits := again.mono (fun _ h => ⟨h.1,h.2.2⟩ :
    ∀ p, _ → (∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧ EverySpectatorEditSplits K C.i E p)
  refine ⟨?_,C.physical_split_of_sector_clearance caps clear splits⟩
  obtain ⟨δ,pos,moves⟩ := C.nearby_motion_fixing_spectator_neighborhood caps clear
  refine ⟨δ,pos,?_⟩
  apply (splits.and_eventually moves).mono
  rintro p ⟨⟨⟨G,cut⟩,separated⟩,motion⟩
  exact ⟨G,cut,separated,motion G cut⟩

end Trefoil.FocusCases
