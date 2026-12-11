import TrexagonCompat
import MarkedChordFaces

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def sourceBlock (s : ℝ) (late : Bool) : Set Space :=
  E.D.editedSource '' C.sourceTail s late

noncomputable def returnBlock (s : ℝ) (late : Bool) : Set Space :=
  edge (K.curve E.a) (K.curve s) '' C.returnTail s late

noncomputable def smoothingExterior (s : ℝ) (late : Bool) : Set Space :=
  C.sourceBlock s late ∪ C.returnBlock s late

private theorem connected_pair_labels {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Y) (continuousF : Continuous F)
    {A B : Set X} {S T : Set Y}
    (connectedA : IsPreconnected A) (connectedB : IsPreconnected B)
    (closedS : IsClosed S) (closedT : IsClosed T) (apart : Disjoint S T)
    (total : F '' (A ∪ B) = S ∪ T)
    (markA : (F '' A ∩ S).Nonempty) (markB : (F '' B ∩ T).Nonempty) :
    F '' A = S ∧ F '' B = T := by
  have chooseSide {U V W : Set Y} (conn : IsPreconnected U)
      (cv : IsClosed V) (cw : IsClosed W) (away : Disjoint V W)
      (cover : U ⊆ V ∪ W) (mark : (U ∩ V).Nonempty) : U ⊆ V := by
    intro x hx
    rcases cover hx with good|bad
    · exact good
    · obtain ⟨y,_,yv,yw⟩ := isPreconnected_closed_iff.mp conn V W cv cw cover mark ⟨x,hx,bad⟩
      exact (Set.disjoint_left.mp away yv yw).elim
  have coverA : F '' A ⊆ S ∪ T := by
    rw [←total]
    exact image_mono subset_union_left
  have coverB : F '' B ⊆ T ∪ S := by
    rw [union_comm T S,←total]
    exact image_mono subset_union_right
  have left := chooseSide (connectedA.image F continuousF.continuousOn)
    closedS closedT apart coverA markA
  have right := chooseSide (connectedB.image F continuousF.continuousOn)
    closedT closedS apart.symm coverB markB
  have unionImage : F '' A ∪ F '' B = S ∪ T := by simpa only [image_union] using! total
  constructor
  · apply Subset.antisymm left
    intro x hx
    have hx' : x ∈ F '' A ∪ F '' B := unionImage.symm ▸ Or.inl hx
    exact hx'.elim id (fun h => (Set.disjoint_left.mp apart hx (right h)).elim)
  · apply Subset.antisymm right
    intro x hx
    have hx' : x ∈ F '' A ∪ F '' B := unionImage.symm ▸ Or.inr hx
    exact hx'.elim (fun h => (Set.disjoint_left.mp apart (left h) hx).elim) id

private theorem cutTime_zero : C.cutTime 0=(E.D.cut C.i).1 := by simp [cutTime]
private theorem cutTime_one : C.cutTime 1=(E.D.cut C.i).2 := by simp [cutTime]

theorem source_blocks_decomposition {s : ℝ} (hs : s∈Icc E.L E.R)
    (marks : ∀ e : Bool, C.fixedMark s (face e) ∈ Ioo (0:ℝ) 1) :
    C.sourceBlock s false ∪ C.sourceBlock s true =
      (K.curve '' E.D.retainedParams s ∪ spectatorEdges E.D C.i) ∪
      (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) ''
        Icc 0 (C.fixedMark s (face false)) ∪
       edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) ''
        Icc (C.fixedMark s (face true)) 1) := by
  let D := E.D
  have Ra := E.times.2.2.2.2.2
  have inj := D.editedSource_injOn E.anchor Ra hs
  have full := D.editedSource_image hs
  have low := marks false
  have high := marks true
  have lbound : (D.cut C.i).1 ≤ C.sourceFoot s false := by
    simpa only [sourceFoot,C.cutTime_zero] using! C.cutTime_strict.monotone low.1.le
  have rbound : C.sourceFoot s true ≤ (D.cut C.i).2 := by
    simpa only [sourceFoot,C.cutTime_one] using! C.cutTime_strict.monotone high.2.le
  have feet (e : Bool) : C.sourceFoot s e∈Ioo E.a s :=
    C.cutTime_inside hs.1 (Ioo_subset_Icc_self (marks e))
  have tailFull (e : Bool) : C.sourceTail s e ⊆ Icc E.a s := by
    intro t ht
    cases e
    · exact ⟨ht.1,ht.2.trans (feet false).2.le⟩
    · exact ⟨(feet true).1.le.trans ht.1,ht.2⟩
  have splitParam {t : ℝ} (ht : t∈Icc E.a s)
      (outside : t∉Ioo (D.cut C.i).1 (D.cut C.i).2) :
      t∈C.sourceTail s false ∪ C.sourceTail s true := by
    rcases le_or_gt t (D.cut C.i).1 with left|right
    · exact Or.inl ⟨ht.1,left.trans lbound⟩
    · exact Or.inr ⟨rbound.trans (le_of_not_gt (fun h => outside ⟨right,h⟩)),ht.2⟩
  have inSource {x : Space} (h : x∈D.segments) :
      ∃ t∈Icc E.a s, D.editedSource t=x := by
    have h' : x∈D.editedSource '' Icc E.a s := full.symm ▸ Or.inr h
    exact h'
  ext x
  constructor
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    all_goals
      have tfull : t∈Icc E.a s := tailFull _ ht
      have on := mem_image_of_mem D.editedSource tfull
      rw [full] at on
      rcases on with kept|cut
      · exact Or.inl (Or.inl kept)
      obtain ⟨j,hj,u,hu,eq⟩ := mem_iUnion₂.mp cut
      by_cases same : j=C.i
      swap
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨same,hj⟩,u,hu,eq⟩))
      subst j
      have atParam : t=C.cutTime u := inj tfull
        (Ioo_subset_Icc_self (C.cutTime_inside hs.1 hu))
        (eq.symm.trans (C.cutTime_point hu).symm)
    · have ul : u≤C.fixedMark s (face false) := by
        by_contra h
        have lt := C.cutTime_strict (lt_of_not_ge h)
        rw [←atParam] at lt
        exact (not_lt_of_ge ht.2) lt
      exact Or.inr (Or.inl ⟨u,⟨hu.1,ul⟩,eq⟩)
    · have ur : C.fixedMark s (face true)≤u := by
        by_contra h
        have lt := C.cutTime_strict (lt_of_not_ge h)
        rw [←atParam] at lt
        exact (not_lt_of_ge ht.1) lt
      exact Or.inr (Or.inr ⟨u,⟨ur,hu.2⟩,eq⟩)
  · rintro ((⟨t,ht,rfl⟩|spectator)|(⟨u,hu,rfl⟩|⟨u,hu,rfl⟩))
    · have split := splitParam ht.1 (ht.2 C.i C.site)
      rcases split with early|late
      · exact Or.inl ⟨t,early,D.editedSource_retained ht.2⟩
      · exact Or.inr ⟨t,late,D.editedSource_retained ht.2⟩
    · obtain ⟨j,hj,jx⟩ := mem_iUnion₂.mp spectator
      have other := Finset.mem_erase.mp hj
      obtain ⟨t,ht,eq⟩ := inSource (mem_iUnion₂.mpr ⟨j,other.2,jx⟩)
      have outside : t∉Ioo (D.cut C.i).1 (D.cut C.i).2 := by
        intro inside
        have ip := D.localEdge C.i C.site
          (show D.editedSource t∈cutEdge K (D.cut C.i) from ?_)
        · exact Set.disjoint_left.mp (D.apart C.site other.2 other.1.symm) ip
            (eq.symm ▸ D.localEdge j other.2 jx)
        rw [D.editedSource_cut C.site (Ioo_subset_Icc_self inside)]
        refine ⟨_,⟨div_nonneg (sub_nonneg.mpr inside.1.le)
          (sub_nonneg.mpr (inside.1.trans inside.2).le),?_⟩,rfl⟩
        exact (div_le_one (sub_pos.mpr (inside.1.trans inside.2))).mpr
          (sub_le_sub_right inside.2.le _)
      rcases splitParam ht outside with early|late
      · exact Or.inl ⟨t,early,eq⟩
      · exact Or.inr ⟨t,late,eq⟩
    · have ufull : u∈Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans low.2.le⟩
      exact Or.inl ⟨C.cutTime u,⟨(C.cutTime_inside hs.1 ufull).1.le,
        C.cutTime_strict.monotone hu.2⟩,C.cutTime_point ufull⟩
    · have ufull : u∈Icc (0:ℝ) 1 := ⟨high.1.le.trans hu.1,hu.2⟩
      exact Or.inr ⟨C.cutTime u,⟨C.cutTime_strict.monotone hu.1,
        (C.cutTime_inside hs.1 ufull).2.le⟩,C.cutTime_point ufull⟩

private theorem sourceBlock_preconnected (s : ℝ) (late : Bool) :
    IsPreconnected (C.sourceBlock s late) := by
  cases late <;> exact isPreconnected_Icc.image _ E.D.editedSource_continuous.continuousOn

private theorem sourceBlock_closed (s : ℝ) (late : Bool) :
    IsClosed (C.sourceBlock s late) := by
  cases late <;> exact (isCompact_Icc.image E.D.editedSource_continuous).isClosed

private theorem sourceBlock_foot {s : ℝ} (hs : s∈Icc E.L E.R)
    (marks : ∀ e : Bool, C.fixedMark s (face e) ∈ Ioo (0:ℝ) 1) (e : Bool) :
    E.D.editedSource (C.sourceFoot s e) ∈ C.sourceBlock s e := by
  have inside := C.cutTime_inside hs.1 (Ioo_subset_Icc_self (marks e))
  refine ⟨C.sourceFoot s e,?_,rfl⟩
  cases e
  · exact ⟨inside.1.le,le_rfl⟩
  · exact ⟨le_rfl,inside.2.le⟩

private theorem sourceBlocks_disjoint {s : ℝ} (hs : s∈Icc E.L E.R)
    (bounds : ∀ e, C.sourceFoot s e∈Ioo E.a s)
    (ordered : C.sourceFoot s false < C.sourceFoot s true) :
    Disjoint (C.sourceBlock s false) (C.sourceBlock s true) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have uu : u∈Icc E.a s := ⟨hu.1,hu.2.trans (bounds false).2.le⟩
  have vv : v∈Icc E.a s := ⟨(bounds true).1.le.trans hv.1,hv.2⟩
  have evu := E.D.editedSource_injOn E.anchor E.times.2.2.2.2.2 hs vv uu eq
  subst v
  exact (not_le_of_gt ordered) (hv.1.trans hu.2)

theorem source_blocks_of_exterior {s t : ℝ}
    (hs : s∈Icc E.L E.R) (ht : t∈Icc E.L E.R)
    (marksS : ∀ e : Bool, C.fixedMark s (face e) ∈ Ioo (0:ℝ) 1)
    (marksT : ∀ e : Bool, C.fixedMark t (face e) ∈ Ioo (0:ℝ) 1)
    (orderedT : C.sourceFoot t false < C.sourceFoot t true)
    (H : Space ≃ₜ Space)
    (spectators : ∀ x∈spectatorEdges E.D C.i, H x=x)
    (retained : H '' (K.curve '' E.D.retainedParams s)=K.curve '' E.D.retainedParams t)
    (chord : CarriesChordExterior H
      (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (C.fixedMark s (face false)) (C.fixedMark s (face true))
      (C.fixedMark t (face false)) (C.fixedMark t (face true))) :
    ∀ e : Bool, H '' C.sourceBlock s e=C.sourceBlock t e := by
  have fixedImage : H '' spectatorEdges E.D C.i=spectatorEdges E.D C.i := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [spectators y hy] using! hy
    · intro hx
      exact ⟨x,hx,spectators x hx⟩
  have total : H '' (C.sourceBlock s false ∪ C.sourceBlock s true) =
      C.sourceBlock t false ∪ C.sourceBlock t true := by
    rw [C.source_blocks_decomposition hs marksS,C.source_blocks_decomposition ht marksT]
    simp only [image_union,retained,fixedImage,chord.2.2.1,chord.2.2.2]
  have footMap (e : Bool) : H (E.D.editedSource (C.sourceFoot s e))=
      E.D.editedSource (C.sourceFoot t e) := by
    change H (E.D.editedSource (C.cutTime (C.fixedMark s (face e))))=
      E.D.editedSource (C.cutTime (C.fixedMark t (face e)))
    rw [C.cutTime_point (Ioo_subset_Icc_self (marksS e)),
      C.cutTime_point (Ioo_subset_Icc_self (marksT e))]
    cases e
    · exact chord.1
    · exact chord.2.1
  have marks (e : Bool) : (H '' C.sourceBlock s e ∩ C.sourceBlock t e).Nonempty :=
    ⟨H (E.D.editedSource (C.sourceFoot s e)),
      mem_image_of_mem _ (C.sourceBlock_foot hs marksS e),
      (footMap e).symm ▸ C.sourceBlock_foot ht marksT e⟩
  have bounds (e : Bool) : C.sourceFoot t e∈Ioo E.a t :=
    C.cutTime_inside ht.1 (Ioo_subset_Icc_self (marksT e))
  have both := connected_pair_labels H H.continuous
    (C.sourceBlock_preconnected s false) (C.sourceBlock_preconnected s true)
    (C.sourceBlock_closed t false) (C.sourceBlock_closed t true)
    (C.sourceBlocks_disjoint ht bounds orderedT) total (marks false) (marks true)
  intro e
  cases e
  · exact both.1
  · exact both.2

theorem labeled_common_exterior :
    ∀ᶠ s in 𝓝 E.b, ∀ᶠ t in 𝓝 E.b,
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ u x, x∈spectatorEdges E.D C.i → H u x=x) ∧
        H 1 '' (K.curve '' E.D.retainedParams s)=K.curve '' E.D.retainedParams t ∧
        CarriesChordExterior (H 1)
          (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
          (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
          (C.v+C.shift s-C.radius) (C.v+C.shift s+C.radius)
          (C.v+C.shift t-C.radius) (C.v+C.shift t+C.radius) ∧
        CarriesChordExterior (H 1)
          (K.curve E.a) (K.curve s) (K.curve E.a) (K.curve t)
          ((C.w-C.radius)/C.scale s) ((C.w+C.radius)/C.scale s)
          ((C.w-C.radius)/C.scale t) ((C.w+C.radius)/C.scale t) ∧
        ∀ e : Bool, H 1 '' C.sourceBlock s e=C.sourceBlock t e := by
  have near : ∀ᶠ s in 𝓝 E.b, s∈Icc E.L E.R :=
    mem_of_superset (isOpen_Ioo.mem_nhds
      (show E.b∈Ioo E.L E.R from
        ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩))
      Ioo_subset_Icc_self
  filter_upwards [C.common_exterior,C.marks,near] with s exterior marksS hs
  filter_upwards [exterior,C.marks,C.feet_order,near] with t transport marksT orderT ht
  obtain ⟨H,cf,ci,start,fixed,retained,chord,returning⟩ := transport
  refine ⟨H,cf,ci,start,fixed,retained,chord,returning,?_⟩
  apply C.source_blocks_of_exterior hs ht
    (fun e => (marksS (face e)).1) (fun e => (marksT (face e)).1)
    orderT.2.1 (H 1) (fixed 1) retained
  convert! chord using 1 <;> norm_num [fixedMark,face] <;> ring

theorem labeled_smoothing_exterior :
    ∀ᶠ s in 𝓝 E.b, ∀ᶠ t in 𝓝 E.b,
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ u x, x∈spectatorEdges E.D C.i → H u x=x) ∧
        (∀ e : Bool, H 1 '' C.sourceBlock s e=C.sourceBlock t e) ∧
        (∀ e : Bool, H 1 '' C.returnBlock s e=C.returnBlock t e) ∧
        (∀ e : Bool, H 1 '' C.smoothingExterior s e=C.smoothingExterior t e) ∧
        ∀ e : Bool,
          H 1 (E.D.editedSource (C.sourceFoot s e))=
            E.D.editedSource (C.sourceFoot t e) ∧
          H 1 (edge (K.curve E.a) (K.curve s) (C.returnFoot s e))=
            edge (K.curve E.a) (K.curve t) (C.returnFoot t e) := by
  filter_upwards [C.labeled_common_exterior,C.marks] with s exterior marksS
  filter_upwards [exterior,C.marks] with t transport marksT
  obtain ⟨H,cf,ci,start,fixed,_,chord,returning,blocks⟩ := transport
  have sourceChord : CarriesChordExterior (H 1)
      (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (C.fixedMark s (face false)) (C.fixedMark s (face true))
      (C.fixedMark t (face false)) (C.fixedMark t (face true)) := by
    convert! chord using 1 <;> norm_num [fixedMark,face] <;> ring
  have returnChord : CarriesChordExterior (H 1)
      (K.curve E.a) (K.curve s) (K.curve E.a) (K.curve t)
      (C.returnFoot s false) (C.returnFoot s true)
      (C.returnFoot t false) (C.returnFoot t true) := by
    convert! returning using 1 <;> norm_num [returnFoot,movingMark,face] <;> ring
  have returns (e : Bool) : H 1 '' C.returnBlock s e=C.returnBlock t e := by
    cases e
    · exact returnChord.2.2.1
    · exact returnChord.2.2.2
  refine ⟨H,cf,ci,start,fixed,blocks,returns,?_,?_⟩
  · intro e
    simp only [smoothingExterior,image_union,blocks,returns]
  · intro e
    constructor
    · change H 1 (E.D.editedSource (C.cutTime (C.fixedMark s (face e))))=
        E.D.editedSource (C.cutTime (C.fixedMark t (face e)))
      rw [C.cutTime_point (u:=C.fixedMark s (face e))
          (Ioo_subset_Icc_self (marksS (face e)).1),
        C.cutTime_point (u:=C.fixedMark t (face e))
          (Ioo_subset_Icc_self (marksT (face e)).1)]
      cases e
      · exact sourceChord.1
      · exact sourceChord.2.1
    · cases e
      · exact returnChord.1
      · exact returnChord.2.1

end
end Trefoil.Tangle.MarkedCrossingChart
