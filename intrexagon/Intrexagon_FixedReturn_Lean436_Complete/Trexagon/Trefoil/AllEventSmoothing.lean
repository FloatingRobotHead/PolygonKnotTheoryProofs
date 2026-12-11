import TrexagonCompat
import Trefoil.BufferedClosurePair
import Trefoil.AdverseBufferedClearance
import Trefoil.RetainedChordIncidence

namespace Trefoil.FocusCases
open Set Filter Metric Cone OneHole OneHole.Extraction PhysicalWall Tangle
open scoped Topology
noncomputable section

noncomputable def orderedClosedRooms {K : AnalyticKnot} (E : Event K) (j : ℝ) (late : Bool) : Set Space :=
  ⋃ k∈E.D.sites, ⋃ (_ : if late then j<k else k<j), closure (E.D.room k)

theorem split_of_buffered_sides_and_rooms {K : AnalyticKnot} {a t i p q ρ : ℝ} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (ha : a∈Ico (0:ℝ) 1) (site : i∈physicalSites K a t) (loc : LocalizedLoss K a t i ρ E)
    (qpos : 0<q) (small : ρ<q/2) (rp : 0≤ρ)
    (aligned : Aligned (source K a t) (axis K a t)) (hit : K.curve i-K.curve t=p • axis K a t)
    (np : ¬LiesInPlane K) (noHex : ¬HasTrefoilHexagon K)
    (supply : ∃ᶠ z : Marks in 𝓝 (eventMarks E i), (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      Protected K a t p (4*q) z)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b))
    (outside : Disjoint C.attachmentSectors
      (((K.curve '' Icc E.a (E.D.cut C.i).1) \ thickening q (contactCenters K a t (Ioc p 1))) ∪
       ((K.curve '' Icc (E.D.cut C.i).2 E.b) \ thickening q (contactCenters K a t (Ico 0 p))))) :
    SphereSeparated (C.componentTrace E.b true ∪ orderedClosedRooms E i true)
      (C.componentTrace E.b false ∪ orderedClosedRooms E i false) := by
  have active := C.active_site_eq loc
  subst i
  let I := Ioc p 1
  let J := Ico 0 p
  let U := thickening q (contactCenters K a t I)
  let V := thickening q (contactCenters K a t J)
  have incl (M : Set ℝ) : cthickening (q+q) (thickening q (contactCenters K a t M))⊆tube K a t M (4*q) := by
    rw [tube_eq_centers M (by positivity)]
    exact (cthickening_thickening_subset (add_nonneg qpos.le qpos.le) q (contactCenters K a t M)).trans
      (cthickening_mono (by linarith : q+q+q≤4*q) _)
  have span := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  obtain ⟨al,li,ir,rl⟩ := E.D.order C.i C.site
  have Lb := E.times.2.1.trans E.times.2.2.1
  have inEarly : edge (K.curve (E.D.cut C.i).1) (K.curve E.a) '' Ioo 0 1 ⊆ C.attachmentSectors := by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_iUnion.mpr ⟨(0:ℝ),mem_iUnion.mpr ⟨(0:ℝ),mem_iUnion.mpr ⟨zero_lt_one,
      Or.inl (Or.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩)⟩⟩⟩
  have inLate : edge (K.curve E.b) (K.curve (E.D.cut C.i).2) '' Ioo 0 1 ⊆ C.attachmentSectors := by
    intro x hx
    exact mem_iUnion.mpr ⟨(0:ℝ),mem_iUnion.mpr ⟨(0:ℝ),mem_iUnion.mpr ⟨zero_lt_one,Or.inr (Or.inr hx)⟩⟩⟩
  have split := sphere_of_buffered_good_cuts np qpos al (li.trans ir) (rl.trans Lb) span
    (U:=U) (V:=V) isOpen_thickening isOpen_thickening
    (outside.mono inEarly subset_union_left) (outside.mono inLate subset_union_right) apart
    (supply.mono (by
      rintro z ⟨⟨G,cut⟩,safe⟩
      obtain ⟨H,r,pos,into,out⟩ := SpectatorEdit.protected_envelopes_split_from_last cut noHex safe
      exact ⟨cut.firstSimple,cut.secondSimple,H,r,pos,fun y h => into (h.imp_right (fun g => incl J g)),
        fun y h => out (h.imp_right (fun g => incl I g))⟩))
  have rooms := actual_spectator_rooms ha site loc (le_refl ρ) aligned hit
  have smallRoom (M : Set ℝ) : tube K a t M ρ ⊆ thickening q (contactCenters K a t M) := by
    rw [tube_eq_centers M rp]
    exact cthickening_subset_thickening' qpos (by linarith) _
  have earlyRoom : E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ⊆ K.curve '' Icc E.a (E.D.cut C.i).1 ∪ U := by
    rw [E.D.editedSource_early_image C.site]
    apply union_subset (fun y hy => Or.inl (image_mono (Set.sep_subset _ _) hy))
    intro y hy
    obtain ⟨j,hj,edge⟩ := mem_iUnion₂.mp hy
    obtain ⟨hj',ji⟩ := Finset.mem_filter.mp hj
    exact Or.inr (smallRoom I ((rooms j hj').2 ji (E.D.localEdge j hj' edge)))
  have lateRoom : E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ⊆ K.curve '' Icc (E.D.cut C.i).2 E.b ∪ V := by
    rw [E.D.editedSource_late_image C.site Lb.le]
    apply union_subset (fun y hy => Or.inl (image_mono (Set.sep_subset _ _) hy))
    intro y hy
    obtain ⟨j,hj,edge⟩ := mem_iUnion₂.mp hy
    obtain ⟨hj',ij⟩ := Finset.mem_filter.mp hj
    exact Or.inr (smallRoom J ((rooms j hj').1 ij (E.D.localEdge j hj' edge)))
  have near (s) (hs : s∈Icc (E.D.cut C.i).1 (E.D.cut C.i).2) : dist (K.curve s) (K.curve C.i)<ρ :=
    loc.support C.i (E.D.localArc C.i C.site ⟨s,hs,rfl⟩)
  have width : dist (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)<q :=
    (dist_triangle_right _ _ (K.curve C.i)).trans_lt (by
      have first := near _ (left_mem_Icc.mpr (li.trans ir).le)
      have last := near _ (right_mem_Icc.mpr (li.trans ir).le)
      linarith only [first,last,small])
  have closedRooms (k) (M : Set ℝ) (h : E.D.room k⊆tube K a t M ρ) :
      closure (E.D.room k)⊆thickening q (contactCenters K a t M) := by
    rw [tube_eq_centers M rp] at h
    exact (closure_minimal h isClosed_cthickening).trans (cthickening_subset_thickening' qpos (by linarith) _)
  have earlySubset : orderedClosedRooms E C.i false⊆U := by
    intro y hy
    obtain ⟨k,hk,mem⟩ := mem_iUnion₂.mp hy
    obtain ⟨ord,room⟩ := mem_iUnion.mp mem
    exact closedRooms k I ((rooms k hk).2 ord) room
  have lateSubset : orderedClosedRooms E C.i true⊆V := by
    intro y hy
    obtain ⟨k,hk,mem⟩ := mem_iUnion₂.mp hy
    obtain ⟨ord,room⟩ := mem_iUnion.mp mem
    exact closedRooms k J ((rooms k hk).1 ord) room
  have stronger : SphereSeparated (C.componentTrace E.b true ∪ V) (C.componentTrace E.b false ∪ U) := by
    apply C.physical_split_including_buffers caps (U:=U) (V:=V) isOpen_thickening isOpen_thickening width
    · apply outside.mono_right
      rintro y (⟨h,out⟩|⟨h,out⟩)
      · exact Or.inl ⟨(earlyRoom h).resolve_right out,out⟩
      · exact Or.inr ⟨(lateRoom h).resolve_right out,out⟩
    · obtain ⟨H,r,pos,into,out⟩ := split
      refine ⟨H,r,pos,?_,?_⟩
      · rintro y ((src|side)|room)
        · exact into ((lateRoom src).elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (self_subset_cthickening V h)))
        · exact into (Or.inl (Or.inr side))
        · exact into (Or.inr room)
      · rintro y ((src|side)|room)
        · exact out ((earlyRoom src).elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (self_subset_cthickening U h)))
        · obtain ⟨k,hk,eq⟩ := side
          exact out (Or.inl (Or.inr ⟨1-k,⟨sub_nonneg.mpr hk.2,by linarith [hk.1]⟩,
            (EndpointBall.revEdge _ _ _).trans eq⟩))
        · exact out (Or.inr room)
  obtain ⟨W,r,pos,into,out⟩ := stronger
  exact ⟨W,r,pos,fun _ h => into (h.imp_right (fun hx => lateSubset hx)),fun _ h => out (h.imp_right (fun hx => earlySubset hx))⟩

theorem split_of_buffered_sides {K : AnalyticKnot} {a t i p q ρ : ℝ} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (ha : a∈Ico (0:ℝ) 1) (site : i∈physicalSites K a t) (loc : LocalizedLoss K a t i ρ E)
    (qpos : 0<q) (small : ρ<q/2) (rp : 0≤ρ)
    (aligned : Aligned (source K a t) (axis K a t)) (hit : K.curve i-K.curve t=p • axis K a t)
    (np : ¬LiesInPlane K) (noHex : ¬HasTrefoilHexagon K)
    (supply : ∃ᶠ z : Marks in 𝓝 (eventMarks E i), (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      Protected K a t p (4*q) z)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b))
    (outside : Disjoint C.attachmentSectors
      (((K.curve '' Icc E.a (E.D.cut C.i).1) \ thickening q (contactCenters K a t (Ioc p 1))) ∪
       ((K.curve '' Icc (E.D.cut C.i).2 E.b) \ thickening q (contactCenters K a t (Ico 0 p))))) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨W,r,pos,into,out⟩ := split_of_buffered_sides_and_rooms C caps ha site loc qpos small rp
    aligned hit np noHex supply apart outside
  exact ⟨W,r,pos,fun _ h => into (.inl h),fun _ h => out (.inl h)⟩

open private event_cuts from PhysicalWallFixedEvent

theorem aligned_smoothing_and_rooms_every_event {K : AnalyticKnot} {a t j : ℝ}
    (R : ContactRuling K a t) (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (ex : Exposed K a) (site : j∈physicalSites K a t)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (aligned : Aligned (source K a t) (axis K a t)) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t j δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        (∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
          edge (E.D.editedSource (C.sourceFoot E.b e))
            (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ)) →
        SphereSeparated (C.componentTrace E.b true ∪ orderedClosedRooms E j true)
          (C.componentTrace E.b false ∪ orderedClosedRooms E j false) := by
  obtain ⟨x,hx,orig⟩ := site.2
  let u := (t-j)/(t-a)
  have tp := sub_pos.mpr ht.1
  have hu : u∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr site.1.2) tp,(div_lt_one tp).mpr (by linarith [site.1.1])⟩
  have mark : (1-u)*t+u*a=j := by dsimp [u]; field_simp [tp.ne'] <;> ring
  let p := 1-x
  have hp : p∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have hit : K.curve j-K.curve t=p • axis K a t := by rw [orig]; unfold p axis edge; module
  have inc : source K a t u=p • axis K a t := by simpa [source,mark] using! hit
  obtain ⟨e,ep,prot⟩ := nearby_private_protection K ha ht ex aligned hu hp inc
  dsimp only at prot
  rw [mark] at prot
  have swap : Continuous (fun z : Marks => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
  have safe : ∀ᶠ z : Marks in 𝓝 ((a,j),(j,t)), Protected K a t p e z :=
    (swap.continuousAt (x:=((a,j),(j,t)))).eventually prot
  obtain ⟨U,sub,ou,mem⟩ := _root_.mem_nhds_iff.mp safe
  obtain ⟨η,ηp,marks⟩ := ProofBlocks.event_marks_in_neighborhood (K:=K) (i:=j) ht.2 (ou.mem_nhds mem)
  let q := e/4
  have qp : 0<q := by dsimp [q]; positivity
  have eq : 4*q=e := by dsimp [q]; ring
  let I := Ioc p 1
  let J := Ico 0 p
  let U := thickening q (contactCenters K a t I)
  let V := thickening q (contactCenters K a t J)
  have anchor : K.curve a∈U := self_subset_thickening qp _ ⟨K.curve a-K.curve t,
    ⟨⟨1,⟨hp.2,le_rfl⟩,by simp [axis]⟩,a,left_mem_Icc.mpr ht.1.le,rfl⟩,sub_add_cancel ..⟩
  have terminal : K.curve t∈V := self_subset_thickening qp _ ⟨K.curve t-K.curve t,
    ⟨⟨0,⟨le_rfl,hp.1⟩,by simp⟩,t,right_mem_Icc.mpr ht.1.le,rfl⟩,sub_add_cancel ..⟩
  have rooms (k) (hk : k∈physicalSites K a t) : (k < j → K.curve k∈U) ∧ (j < k → K.curve k∈V) := by
    obtain ⟨y,hy,ky⟩ := hk.2
    have member (M : Set ℝ) (hm : 1-y∈M) : K.curve k∈thickening q (contactCenters K a t M) := by
      apply self_subset_thickening qp
      refine ⟨K.curve k-K.curve t,⟨⟨1-y,hm,?_⟩,k,Ioo_subset_Icc_self hk.1,rfl⟩,sub_add_cancel ..⟩
      rw [ky]; unfold axis edge; module
    have less {k j y x : ℝ} (sk : k∈Ioo a t) (sj : j∈Ioo a t) (vy : y∈Ioo (0:ℝ) 1)
        (vx : x∈Ioo (0:ℝ) 1) (h₁ : K.curve k=edge (K.curve a) (K.curve t) y)
        (h₂ : K.curve j=edge (K.curve a) (K.curve t) x) (ord : k<j) : y<x := by
      rcases lt_trichotomy y x with done|eq|rev
      · exact done
      · exact (curve_distinct_short K ord (by linarith [sk.1,sj.2,ht.2])
          (h₂.trans (eq ▸ h₁.symm))).elim
      · exact (ord.asymm (ProofBlocks.aligned_original_hit_order ht.1 aligned (Ioo_subset_Icc_self sj)
          (Ioo_subset_Icc_self sk) (Ioo_subset_Icc_self vx) (Ioo_subset_Icc_self vy) h₂ h₁ rev)).elim
    exact ⟨fun ord => member I ⟨sub_lt_sub_left (less hk.1 site.1 hy hx ky orig ord) _,by linarith [hy.1]⟩,
      fun ord => member J ⟨by linarith [hy.2],sub_lt_sub_left (less site.1 hk.1 hx hy orig ky ord) _⟩⟩
  obtain ⟨δ,dp,free⟩ := labelled_sector_clearance ht.2 site (.inr (R.fans j ⟨site.1.1,site.1.2.trans ht.2⟩))
    isOpen_thickening isOpen_thickening anchor terminal rooms
  obtain ⟨σ,sp,apart⟩ := ProofBlocks.aligned_event_closures_disjoint R site ht.2 aligned
  let d := min (min δ σ) (min η (q/4))
  have positive : 0<d := lt_min (lt_min dp sp) (lt_min ηp (by positivity))
  refine ⟨d,positive,?_⟩
  intro E loc C caps
  have nearby := marks E (loc.mono ((min_le_right ..).trans (min_le_left ..)))
  have freq : ∃ᶠ z : Marks in 𝓝 (eventMarks E j),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧ Protected K a t p (4*q) z := by
    apply ((event_cuts kn loc).and_eventually (ou.mem_nhds nearby)).mono
    intro z hz
    exact ⟨hz.1,eq.symm ▸ sub hz.2⟩
  have size : d≤q/4 := (min_le_right ..).trans (min_le_right ..)
  exact split_of_buffered_sides_and_rooms C caps ha site loc qp (by linarith only [size,qp]) positive.le
    aligned hit (nonplanar_of_knotted K kn) nh freq
    (apart E (loc.mono ((min_le_left ..).trans (min_le_right ..))) C)
    (free E C (loc.mono ((min_le_left ..).trans (min_le_left ..))))

theorem aligned_smoothing_every_event {K : AnalyticKnot} {a t j : ℝ}
    (R : ContactRuling K a t) (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (ex : Exposed K a) (site : j∈physicalSites K a t)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (aligned : Aligned (source K a t) (axis K a t)) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t j δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        (∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
          edge (E.D.editedSource (C.sourceFoot E.b e))
            (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ)) →
        SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨δ,pos,all⟩ := aligned_smoothing_and_rooms_every_event R ha ht ex site kn nh aligned
  refine ⟨δ,pos,?_⟩
  intro E loc C caps
  obtain ⟨W,r,rp,late,early⟩ := all E loc C caps
  exact ⟨W,r,rp,fun _ h => late (.inl h),fun _ h => early (.inl h)⟩

end
end Trefoil.FocusCases
