import TrexagonCompat
import Trefoil.MarkedConnectorStraightening
import Trefoil.SpectatorSmoothingMotion
import Trefoil.PrivateCutMotion

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : CrossingWindow K}

noncomputable def physicalPath (C : MarkedCrossingChart E) (s : ℝ) (e : Bool) : ConnectorPath where
  endPoint := K.curve (if e then s else E.a)
  returnFoot := edge (K.curve E.a) (K.curve s) (C.returnFoot s e)
  cutFoot := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) (C.fixedMark s (face e))
  cutPoint := K.curve (if e then (E.D.cut C.i).2 else (E.D.cut C.i).1)

private theorem edge_segment (A B : Space) : edge A B '' Icc (0:ℝ) 1=segment ℝ A B :=
  (segment_eq_image ℝ A B).symm

private theorem connectorAlong_eq {C : MarkedCrossingChart E} {s : ℝ} (e : Bool)
    (source : ℝ → Space) (f : C.fixedMark s (face e)∈Icc (0:ℝ) 1)
    (g : C.returnFoot s e∈Icc (0:ℝ) 1) :
    C.connectorAlong source s e=source '' C.outsideCut s e ∪ (C.physicalPath s e).trace := by
  have front (A B : Space) {f : ℝ} (lo : 0≤f) :
      edge A B '' Icc 0 f=edge A (edge A B f) '' Icc 0 1 := by
    rw [edge_interval _ _ lo,edge_segment A (edge A B f)]
    simp [edge]
  have back (A B : Space) {f : ℝ} (hi : f≤1) :
      edge A B '' Icc f 1=edge B (edge A B f) '' Icc 0 1 := by
    rw [edge_interval _ _ hi,edge_segment B (edge A B f),segment_symm]
    simp [edge]
  have rev (A B : Space) : edge A B '' Icc (0:ℝ) 1=edge B A '' Icc 0 1 := by
    rw [edge_segment A B,edge_segment B A,segment_symm]
  cases e
  · simp only [connectorAlong,outsideCut,physicalPath,ConnectorPath.trace,threeEdges,Bool.false_eq_true,↓reduceIte]
    rw [front _ _ f.1,front _ _ g.1,rev (K.curve (E.D.cut C.i).1) (edge _ _ _)]
    ac_rfl
  · simp only [connectorAlong,outsideCut,physicalPath,ConnectorPath.trace,threeEdges,↓reduceIte]
    rw [back _ _ f.2,back _ _ g.2,rev (K.curve (E.D.cut C.i).2) (edge _ _ _)]
    ac_rfl

noncomputable def sourcePieces (C : MarkedCrossingChart E) (s : ℝ) :=
  (K.curve '' C.outsideCut s false) ∪ (K.curve '' C.outsideCut s true)

structure AccessibleSlice (C : MarkedCrossingChart E) (s : ℝ) (M : Set Space) where
  early : (C.physicalPath s false).Clear ((C.sourcePieces s ∪ M) ∪ (C.physicalPath s true).straight)
  late : (C.physicalPath s true).Clear ((C.sourcePieces s ∪ M) ∪ (C.physicalPath s false).trace)
  spectators : C.SpectatorWindows s (M ∪ ((C.physicalPath s false).trace ∪ (C.physicalPath s true).trace))

noncomputable def sourceSide (C : MarkedCrossingChart E) (s : ℝ) (e : Bool) :=
  if e then closedArc K (E.D.cut C.i).2 s else closedArc K E.a (E.D.cut C.i).1

private theorem sourceSide_eq (C : MarkedCrossingChart E) (s : ℝ) (e : Bool) :
    C.sourceSide s e=K.curve '' C.outsideCut s e ∪ (C.physicalPath s e).straight := by
  cases e
  · simp only [sourceSide,outsideCut,closedArc,shortcut,physicalPath,ConnectorPath.straight,Bool.false_eq_true,↓reduceIte]
    congr 1
    rw [edge_segment,edge_segment,segment_symm]
  · rfl

theorem chart_smoothing_motion_on_accessible_slices (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, ∀ᶠ s in 𝓝 E.b, ∀ M : Set Space, IsClosed M → C.AccessibleSlice s M →
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        (∀ t x, x∈M → H t x=x) ∧ ∀ e,
          H 1 '' C.sourceSide s e=range (C.smoothingCircle s e) ∧
          (C.physicalPath s e).Marks (H 1) ∧ ∀ u : Time,
            H 1 (edge (C.physicalPath s e).endPoint (C.physicalPath s e).cutPoint ((2-u.val)/4))=
              C.endCap s (face e) u := by
  obtain ⟨C,near⟩ := chart_circles_with_spectators_near F
  refine ⟨C,?_⟩
  have c := (K.analytic.contDiff (n:=1)).continuous
  filter_upwards [near,C.marks,eventually_gt_nhds (E.times.2.1.trans E.times.2.2.1)] with s tr marks hs
  intro M closed W
  let P := C.physicalPath s
  have closedSource : IsClosed (C.sourcePieces s ∪ M) :=
    ((isCompact_Icc.image c).isClosed.union (isCompact_Icc.image c).isClosed).union closed
  obtain ⟨A,ca,ia,az,af,am⟩ := ConnectorPath.pair_motion P closedSource W.early W.late
  obtain ⟨B,cb,ib,bz,bf,_,bm⟩ := W.spectators.motion hs.le
  let H (t : Time) := (A t).trans (B t)
  have keeps e (x) (hx : x∈(P e).trace) : B 1 x=x := by
    cases e
    · exact bf 1 _ (.inr (.inl hx))
    · exact bf 1 _ (.inr (.inr hx))
  refine ⟨H,cb.comp (continuous_fst.prodMk ca),ia.comp (continuous_fst.prodMk ib),
    fun x => (congrArg (B 0) (az x)).trans (bz x),fun t x hx =>
      (congrArg (B t) (af t x (.inr hx))).trans (bf t x (.inl hx)),?_⟩
  intro e
  have sourceA : A 1 '' (K.curve '' C.outsideCut s e)=K.curve '' C.outsideCut s e := by
    apply Eq.trans (image_congr (g:=id) ?_) (image_id _)
    intro x hx
    cases e
    · exact af 1 _ (.inl (.inl hx))
    · exact af 1 _ (.inl (.inr hx))
  have traceB : B 1 '' (P e).trace=(P e).trace := (image_congr (g:=id) (keeps e)).trans (image_id _)
  have mat : (P e).Marks (H 1) := by
    intro u
    have changeOn (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : H 1 (edge (P e).endPoint (P e).cutPoint v)=
        A 1 (edge (P e).endPoint (P e).cutPoint v) := keeps e _ ((am e).1.subset
          (mem_image_of_mem (A 1) (mem_image_of_mem _ hv)))
    exact ⟨(changeOn _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩).trans ((am e).2 u).1,
      (changeOn _ ⟨by linarith [u.property.2],by linarith [u.property.1]⟩).trans ((am e).2 u).2.1,
      (changeOn _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩).trans ((am e).2 u).2.2⟩
  refine ⟨?_,mat,fun u => (mat u).2.1.trans ((tr e).2 u).symm⟩
  change ((B 1) ∘ (A 1)) '' _=_
  rw [sourceSide_eq,image_comp,image_union,sourceA,(am e).1,image_union,bm,traceB,(tr e).1]
  exact (connectorAlong_eq e _ (Ioo_subset_Icc_self (marks (face e)).1)
    (Ioo_subset_Icc_self (marks (face e)).2.1)).symm

private theorem straight_in_triangle (X A B : Space) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    edge A B u∈triangleTrack X A B := by
  have inside : |2*u-1|<1 := abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine ⟨(1,2*u-1),⟨inside,inside.le,le_rfl⟩,?_⟩
  change cornerArc X A B 1 (2*u-1)=edge A B u
  rw [corner_straight X A B (abs_le.mp inside.le),show (1+(2*u-1))/2=u by ring]

theorem AccessibleSlice.simpleClosures {C : MarkedCrossingChart E} {s : ℝ} {M : Set Space}
    (W : C.AccessibleSlice s M) :
    simpleClosure K E.a (E.D.cut C.i).1 ∧ simpleClosure K (E.D.cut C.i).2 s := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ h
    let P := C.physicalPath s false
    have mem := straight_in_triangle P.cutFoot P.endPoint P.cutPoint (u:=1-u)
      ⟨by linarith [hu.2],by linarith [hu.1]⟩
    rw [EndpointBall.revEdge] at mem
    exact Set.disjoint_left.mp W.early.strip₁ mem (.inl (.inl (.inl h)))
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ h
    let P := C.physicalPath s true
    exact Set.disjoint_left.mp W.late.strip₁ (straight_in_triangle P.cutFoot P.endPoint P.cutPoint hu)
      (.inl (.inl (.inr h)))

end
end Trefoil.Tangle.MarkedCrossingChart

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

noncomputable def privateSidePoint (K : AnalyticKnot) (p : Marks) (e : Bool) (v : ℝ) :=
  edge (K.curve (if e then p.2.2 else p.1.1)) (K.curve (if e then p.2.1 else p.1.2)) v

private theorem oriented_marks {K : AnalyticKnot} {p q : Marks} {H : Space ≃ₜ Space}
    (left : MapsClosureChord H K p.1.1 p.1.2 q.1.1 q.1.2)
    (right : MapsClosureChord H K p.2.1 p.2.2 q.2.1 q.2.2) (e : Bool) {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    H (privateSidePoint K p e v)=privateSidePoint K q e v := by
  cases e
  · exact left v hv
  · have eq := right (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩
    simpa only [EndpointBall.revEdge,privateSidePoint,↓reduceIte] using! eq

theorem private_cut_realization_of_accessible_slices {K : AnalyticKnot}
    (knotted : ¬IsUnknot (range K.curve)) (E : CrossingWindow K) (fan : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, ∀ M : Set Space, IsClosed M →
      (∀ e, Disjoint (C.physicalPath E.b e).straight M) → C.AccessibleSlice E.b M →
      ∀ᶠ s in 𝓝 E.b, C.AccessibleSlice s M →
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)), ∃ G : GoodCut K,
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          (∀ x ∈ M, H 1 x=x) ∧
          H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
          H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
          ∀ e (u : Time),
            H 1 (privateSidePoint K p e (u.val/4))=edge (C.physicalPath s e).endPoint (C.physicalPath s e).returnFoot u.val ∧
            H 1 (privateSidePoint K p e ((2-u.val)/4))=C.endCap s (MarkedCrossingChart.face e) u ∧
            H 1 (privateSidePoint K p e ((1+u.val)/2))=edge (C.physicalPath s e).cutFoot (C.physicalPath s e).cutPoint u.val := by
  obtain ⟨C,motion⟩ := MarkedCrossingChart.chart_smoothing_motion_on_accessible_slices fan
  refine ⟨C,?_⟩
  intro M closed miss center
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let p₀ : Marks := ((E.a,l),(r,E.b))
  let q (s : ℝ) : Marks := ((E.a,l),(r,s))
  have cq : Continuous q := by dsimp [q]; fun_prop
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  obtain ⟨_,Lp,pb,bq,qR,Ra⟩ := E.times
  have rb := rL.trans (Lp.trans pb)
  have turn := (bq.trans qR).trans Ra
  obtain ⟨A,_,_,_,_,am⟩ := motion.self_of_nhds M closed center
  have dis : Disjoint (closedArc K E.a l) (closedArc K r E.b) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp C.smoothingCircles_trace.self_of_nhds.2
      ((am false).1.subset (mem_image_of_mem (A 1) hx)) ((am true).1.subset (mem_image_of_mem (A 1) hy))
  have firstClear := miss false
  have lastClear : Disjoint (edge (K.curve r) (K.curve E.b) '' Icc 0 1) M := by
    rw [MarkedCrossingChart.edge_segment,segment_symm,←MarkedCrossingChart.edge_segment]
    exact miss true
  have np := nonplanar_of_knotted K knotted
  obtain ⟨sc,tc⟩ := center.simpleClosures
  have persist := nearby_private_loop_motion_protecting_marks np al (li.trans ir) rb turn sc tc dis closed firstClear lastClear
  have valid : ∀ᶠ s in 𝓝 E.b, _ := (cq.continuousAt (x := E.b)) persist
  have bounds := C.central_attachment_fractions.1
  have v0 : 0<C.v := (div_pos_iff_of_pos_left C.positive).mp (bounds C.v (by simp)).1
  have w0 : 0<C.w := (div_pos_iff_of_pos_left C.positive).mp (bounds C.w (by simp)).1
  have v1 : 0<1-C.v := (div_pos_iff_of_pos_left C.positive).mp (bounds (1-C.v) (by simp)).1
  have w1 : 0<1-C.w := (div_pos_iff_of_pos_left C.positive).mp (bounds (1-C.w) (by simp)).1
  have event : E.b ∈ secantEvents K E.a l r E.L E.R :=
    ⟨⟨(Lp.trans pb).le,(bq.trans qR).le⟩,C.v,⟨v0,by linarith⟩,C.w,⟨w0,by linarith⟩,C.crossing⟩
  have cuts := private_cuts_accumulate np al (li.trans ir) rb turn
    (show C.v∈Ioo (0:ℝ) 1 from ⟨v0,by linarith⟩) (show C.w∈Ioo (0:ℝ) 1 from ⟨w0,by linarith⟩) C.crossing (E.D.transverse C.i C.site E.b event)
  filter_upwards [valid,motion] with s pers ready
  intro slice
  obtain ⟨sc',tc'⟩ := slice.simpleClosures
  obtain ⟨B,cb,ib,bz,bl,br,bc,bd,bfix⟩ := pers sc' tc'
  obtain ⟨F,cf,fi,fz,ff,images⟩ := ready M closed slice
  apply (cuts.and_eventually persist).mono
  rintro p ⟨⟨G,good⟩,persP⟩
  obtain ⟨J,cj,ij,jz,jl,jr,jc,jd,jfix⟩ := persP good.firstSimple good.secondSimple
  let H (t : Time) := ((J t).symm.trans (B t)).trans (F t)
  have transfer (X Y Z T : Set Space) (j : J 1 '' X=Y) (b : B 1 '' X=Z) (f : F 1 '' Z=T) :
      H 1 '' Y=T := by
    rw [←j,image_image]
    change (fun x => F 1 (B 1 ((J 1).symm (J 1 x)))) '' X=T
    simp only [Homeomorph.symm_apply_apply]
    rw [←image_image (g:=F 1) (f:=B 1),b,f]
  refine ⟨G,good,H,cf.comp (continuous_fst.prodMk (cb.comp (continuous_fst.prodMk ij))),
    cj.comp (continuous_fst.prodMk (ib.comp (continuous_fst.prodMk fi))),?_,?_,
    transfer _ _ _ _ jl bl (images false).1,transfer _ _ _ _ jr br (images true).1,?_⟩
  · intro x; change F 0 (B 0 ((J 0).symm x))=x
    rw [fz,bz]; exact (J 0).symm_apply_eq.mpr (jz x).symm
  · intro x hx
    change F 1 (B 1 ((J 1).symm x))=x
    have fixedJ : (J 1).symm x=x := (J 1).symm_apply_eq.mpr (jfix x hx).symm
    exact (congrArg (fun y => F 1 (B 1 y)) fixedJ).trans ((congrArg (F 1) (bfix x hx)).trans (ff 1 x hx))
  · intro e u
    have matchSide (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : H 1 (privateSidePoint K p e v)=
        F 1 (edge (C.physicalPath s e).endPoint (C.physicalPath s e).cutPoint v) := by
      change F 1 (B 1 ((J 1).symm _))=_
      rw [←oriented_marks (p:=p₀) (q:=p) jc jd e hv,(J 1).symm_apply_apply,
        oriented_marks (p:=p₀) (q:=q s) bc bd e hv]
      rfl
    exact ⟨(matchSide _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩).trans ((images e).2.1 u).1,
      (matchSide _ ⟨by linarith [u.property.2],by linarith [u.property.1]⟩).trans ((images e).2.2 u),
      (matchSide _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩).trans ((images e).2.1 u).2.2⟩

end
end Trefoil.OneHole.Extraction
