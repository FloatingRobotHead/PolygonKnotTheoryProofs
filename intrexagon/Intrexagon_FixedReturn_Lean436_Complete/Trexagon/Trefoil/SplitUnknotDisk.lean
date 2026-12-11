import TrexagonCompat
import Trefoil.SplitBandLevelComponent
import Trefoil.CommonSurgery

namespace Trefoil
open Set Filter Metric Topology
open scoped Topology
noncomputable section

noncomputable def equatorialDisk : Set Space := {x | x 2=0 ∧ ‖x‖≤1}

private theorem unknot_disk_retraction {S : Set Space} (unk : IsUnknot S) :
    ∃ (F : Space ≃ₜ Space) (R : C(Space,Space)), F '' S=roundCircle ∧
      (∀ x, F (R x)∈equatorialDisk) ∧ EqOn R id S := by
  obtain ⟨H,_,_,_,onto⟩ := unk
  let F := H 1
  let flat (x : Space) : Space := !₂[x 0,x 1,(0:ℝ)]
  have cf : Continuous flat := by
    apply (PiLp.continuous_toLp 2 (β:=fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous
    · exact continuous_const
  let a (x : Space) := max 1 ‖flat x‖
  have ap (x : Space) : 0<a x := zero_lt_one.trans_le (le_max_left ..)
  let shrink (x : Space) := (a x)⁻¹ • flat x
  have sh : Continuous shrink := (continuous_const.max cf.norm).inv₀ (fun x => (ap x).ne') |>.smul cf
  have lands (x : Space) : shrink x∈equatorialDisk := by
    refine ⟨?_,?_⟩
    · change (a x)⁻¹*(0:ℝ)=0; exact mul_zero _
    · change ‖(a x)⁻¹ • flat x‖≤1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (ap x).le),inv_mul_le_iff₀ (ap x),mul_one]
      exact le_max_right ..
  have fixed {y : Space} (hy : y∈roundCircle) : shrink y=y := by
    obtain ⟨t,rfl⟩ := hy
    let y : Space := !₂[Real.cos t,Real.sin t,(0:ℝ)]
    have fy : flat y=y := by ext i; fin_cases i <;> rfl
    have normY : ‖y‖=1 := by
      rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
      simp [y,Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
    change (max 1 ‖flat y‖)⁻¹ • flat y=y
    simp [fy,normY]
  let R : C(Space,Space) := ⟨fun x => F.symm (shrink (F x)),F.symm.continuous.comp (sh.comp F.continuous)⟩
  refine ⟨F,R,onto,fun x => F.apply_symm_apply _ ▸ lands (F x),?_⟩
  intro x hx; change F.symm (shrink (F x))=x
  rw [fixed (onto ▸ mem_image_of_mem F hx),F.symm_apply_apply]

private theorem disk_square {S : Set Space} {F : Space ≃ₜ Space} {R : C(Space,Space)}
    (lands : ∀ x, F (R x)∈equatorialDisk) (fix : EqOn R id S)
    (bottom top left right : C(Time,Space))
    (bl : left 0=bottom 0) (br : right 0=bottom 1) (tl : left 1=top 0) (tr : right 1=top 1)
    (bd : ∀ z, bottom z∈S ∧ top z∈S ∧ left z∈S ∧ right z∈S) :
    ∃ Q : C(Time × Time,Space), (∀ p, F (Q p)∈equatorialDisk) ∧
      (∀ z u : Time, z.val∈Ioo (0:ℝ) 1 → u.val∈Ioo (0:ℝ) 1 → ‖F (Q (z,u))‖<1) ∧
      ∀ z, Q (z,0)=bottom z ∧ Q (z,1)=top z ∧ Q (0,z)=left z ∧ Q (1,z)=right z := by
  let fill (p : Time × Time) := edge (bottom p.1) (top p.1) p.2.val +
    edge (left p.2) (right p.2) p.1.val -
    edge (edge (bottom 0) (top 0) p.2.val) (edge (bottom 1) (top 1) p.2.val) p.1.val
  have cf : Continuous fill := by unfold fill edge; fun_prop
  let d (t : Time) := t.val*(1-t.val)
  have db (t : Time) : d t∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2),mul_le_one₀ t.property.2
      (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1)⟩
  let a (p : Time × Time) := 1-d p.1*d p.2
  have bounds (p : Time × Time) : a p∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (mul_le_one₀ (db _).2 (db _).1 (db _).2),sub_le_self _ (mul_nonneg (db _).1 (db _).1)⟩
  let Q : C(Time × Time,Space) := ⟨fun p => F.symm (a p • F (R (fill p))),by
    apply F.symm.continuous.comp
    exact (by dsimp [a,d]; fun_prop : Continuous a).smul (F.continuous.comp (R.continuous.comp cf))⟩
  have value (p : Time × Time) : F (Q p)=a p • F (R (fill p)) := F.apply_symm_apply _
  have size (p : Time × Time) : ‖F (Q p)‖≤a p := by
    rw [value,norm_smul,Real.norm_of_nonneg (bounds p).1]
    exact mul_le_of_le_one_right (bounds p).1 (lands _).2
  have onEdge (p : Time × Time) (h : a p=1) : Q p = R (fill p) := F.injective (by rw [value,h,one_smul])
  refine ⟨Q,fun p => ⟨?_,(size p).trans (bounds p).2⟩,?_,?_⟩
  · rw [value]; change a p * (F (R (fill p))) 2=0; rw [(lands _).1,mul_zero]
  · intro z u hz hu
    exact (size _).trans_lt (sub_lt_self _ (mul_pos (mul_pos hz.1 (sub_pos.mpr hz.2))
      (mul_pos hu.1 (sub_pos.mpr hu.2))))
  intro z
  have h0 : fill (z,0)=bottom z := by simp [fill,edge,bl,br]
  have h1 : fill (z,1)=top z := by simp [fill,edge,tl,tr]
  have l0 : fill (0,z)=left z := by simp [fill,edge]
  have l1 : fill (1,z)=right z := by simp [fill,edge]
  rw [onEdge (z,0) (by simp [a,d]),onEdge (z,1) (by simp [a,d]),onEdge (0,z) (by simp [a,d]),
    onEdge (1,z) (by simp [a,d])]
  exact ⟨(congrArg R h0).trans (fix (bd z).1),(congrArg R h1).trans (fix (bd z).2.1),
    (congrArg R l0).trans (fix (bd z).2.2.1),(congrArg R l1).trans (fix (bd z).2.2.2)⟩

namespace Tangle
open private blend_mem from MarkedChordEmbeddedMovie

private theorem MarkedCrossingChart.exterior_paths {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) : ∀ᶠ s in 𝓝 E.b, ∀ e : Bool,
      JoinedIn (E.D.family s ∩ range (C.smoothingCircle s e))
        (C.endCap s (MarkedCrossingChart.face e) 0) (C.endCap s (MarkedCrossingChart.face e) 1) := by
  open MarkedCrossingChart in
  filter_upwards [C.feet_order,C.smoothingCircles_trace,C.smoothingLeg_glue,C.smoothingLeg_continuous,
    isOpen_Ioo.mem_nhds (show E.b∈Ioo E.L E.R from
      ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩)] with s ord traces glue cont win
  intro e
  let G := C.smoothingLeg s e
  let rest := E.D.family s ∩ range (C.smoothingCircle s e)
  have cc (j : Fin 3) : Continuous (G j) := continuous_iff_continuousAt.mpr
    (fun u => (cont e j u).comp (continuousAt_const.prodMk continuousAt_id))
  have cap0 : G 0 1=C.endCap s (MarkedCrossingChart.face e) 0 := glue e 0
  have cap1 : C.endCap s (MarkedCrossingChart.face e) 1=G 2 0 := glue e 1
  have junction : G 2 1=G 0 0 := glue e 2
  have raw : E.D.family s = E.D.editedSource '' Icc E.a s ∪ edge (K.curve E.a) (K.curve s) '' Icc 0 1 := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self win)]
    unfold returnEdge
    exact congrArg (fun X => E.D.editedSource '' Icc E.a s ∪ X)
      ((segment_eq_image ℝ (K.curve s) (K.curve E.a)).symm.trans
        ((segment_symm ℝ _ _).trans (segment_eq_image ℝ (K.curve E.a) (K.curve s))))
  have A (u : Time) : G 0 u∈rest := by
    let x := MarkedCrossingChart.blend (if e then s else E.a) (C.sourceFoot s e) u
    have inTail : x∈C.sourceTail s e := by
      cases e
      · exact (blend_mem (ord.1 false).1.1.le u).1
      · exact (blend_mem (ord.1 true).1.2.le u).2
    have inAll : x∈Icc E.a s := by
      cases e
      · exact ⟨inTail.1,inTail.2.trans (ord.1 false).1.2.le⟩
      · exact ⟨(ord.1 true).1.1.le.trans inTail.1,inTail.2⟩
    change E.D.editedSource x∈E.D.family s ∩ range (C.smoothingCircle s e)
    rw [raw,(traces.1 e).2]
    exact ⟨.inl ⟨x,inAll,rfl⟩,.inl (.inl ⟨x,inTail,rfl⟩)⟩
  have B (u : Time) : G 2 u∈rest := by
    let x := MarkedCrossingChart.blend (C.returnFoot s e) (if e then 1 else 0) u
    have inTail : x∈C.returnTail s e := by
      cases e
      · exact (blend_mem (ord.1 false).2.1.le u).2
      · exact (blend_mem (ord.1 true).2.2.le u).1
    have inAll : x∈Icc (0:ℝ) 1 := by
      cases e
      · exact ⟨inTail.1,inTail.2.trans (ord.1 false).2.2.le⟩
      · exact ⟨(ord.1 true).2.1.le.trans inTail.1,inTail.2⟩
    change edge (K.curve E.a) (K.curve s) x∈E.D.family s ∩ range (C.smoothingCircle s e)
    rw [raw,(traces.1 e).2]
    exact ⟨.inr ⟨x,inAll,rfl⟩,.inl (.inr ⟨x,inTail,rfl⟩)⟩
  have l : JoinedIn rest (G 0 0) (G 0 1) := ⟨⟨⟨G 0,cc 0⟩,rfl,rfl⟩,A⟩
  have h : JoinedIn rest (G 2 0) (G 2 1) := ⟨⟨⟨G 2,cc 2⟩,rfl,rfl⟩,B⟩
  rw [←cap0,cap1]
  exact l.symm.trans (junction ▸ h.symm)

theorem MarkedCrossingChart.split_sphere_meets_unknot_disk_across_rails {K : AnalyticKnot}
    {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
      ∃ F : Space ≃ₜ Space, F '' E.D.family s=roundCircle ∧
        ∀ (W : Space ≃ₜ Space) (r : ℝ),
          MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
          MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
          ∃ Z : Set Space, IsCompact Z ∧ IsConnected Z ∧
            Z⊆F ⁻¹' equatorialDisk ∩ W ⁻¹' sphere 0 r ∧
            (∃ x∈Z, ‖F x‖<1) ∧ ∀ e : Bool, ∃ t : Time, C.box s (boundaryRail (C.height s) e t)∈Z := by
  filter_upwards [C.exterior_paths.filter_mono nhdsWithin_le_nhds,
    C.original_exterior_near.filter_mono nhdsWithin_le_nhds] with s paths orig
  intro unk
  obtain ⟨F,R,onto,lands,fix⟩ := unknot_disk_retraction unk
  refine ⟨F,onto,?_⟩
  intro W r inside outside
  let D := C.box s
  let k := C.height s
  let rail (e : Bool) : C(Time,Space) := ⟨fun z => D (boundaryRail k e z),by
    dsimp [boundaryRail,chordBand]; fun_prop⟩
  have on (e : Bool) (z : Time) : rail e z∈E.D.family s := by
    rw [←orig.2.1]; exact .inr (mem_iUnion.mpr ⟨e,z,rfl⟩)
  let side (e : Bool) : C(Time,Space) := (paths e).somePath.toContinuousMap
  have bottom (e : Bool) : side e 0=rail false (MarkedCrossingChart.face e) := (paths e).somePath.source
  have top (e : Bool) : side e 1=rail true (MarkedCrossingChart.face e) := (paths e).somePath.target
  obtain ⟨Q,disk,interior,boundary⟩ := disk_square lands fix (rail false) (rail true) (side true) (side false)
    (bottom true) (bottom false) (top true) (top false)
    (fun z => ⟨on false z,on true z,((paths true).somePath_mem z).1,((paths false).somePath_mem z).1⟩)
  let f : C(Time × Time,ℝ) := ⟨fun p => r-‖W (Q p)‖,continuous_const.sub (W.continuous.comp Q.continuous).norm⟩
  have neg (z : Time) : f (0,z)<0 := by
    change r-‖W (Q (0,z))‖<0; rw [(boundary z).2.2.1]
    exact sub_neg.mpr (lt_of_not_ge (fun le => outside ((paths true).somePath_mem z).2 (mem_closedBall_zero_iff.mpr le)))
  have pos (z : Time) : 0<f (1,z) := by
    change 0<r-‖W (Q (1,z))‖; rw [(boundary z).2.2.2]
    exact sub_pos.mpr (mem_ball_zero_iff.mp (inside ((paths false).somePath_mem z).2))
  obtain ⟨P,compact,connected,level,⟨x,left⟩,y,right⟩ := connected_level_across_band f neg pos
  refine ⟨Q '' P,compact.image Q.continuous,connected.image _ Q.continuous.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩; exact ⟨disk p,mem_sphere_zero_iff_norm.mpr (sub_eq_zero.mp (level p hp)).symm⟩
  · obtain ⟨⟨z,u⟩,member,half⟩ := connected.isPreconnected.intermediate_value left right
      (f:=fun p : Time × Time => p.2.val) (continuous_subtype_val.comp continuous_snd).continuousOn
      (show (1/2:ℝ)∈Icc (0:Time).val (1:Time).val by constructor <;> norm_num)
    have root := level (z,u) member
    have zi : z.val∈Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne z.property.1 (fun eq => (neg u).ne ((show z=0 from Subtype.ext eq.symm) ▸ root)),
       lt_of_le_of_ne z.property.2 (fun eq => (pos u).ne' ((show z=1 from Subtype.ext eq) ▸ root))⟩
    exact ⟨_,⟨(z,u),member,rfl⟩,interior z u zi (by change u.val=1/2 at half; rw [half]; constructor <;> norm_num)⟩
  · intro e; cases e
    · exact ⟨x,(x,0),left,(boundary x).1⟩
    · exact ⟨y,(y,1),right,(boundary y).2.1⟩

end Tangle
end
end Trefoil
