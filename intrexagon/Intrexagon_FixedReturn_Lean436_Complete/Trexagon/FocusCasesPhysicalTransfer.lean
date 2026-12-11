import TrexagonCompat
import FocusPhysicalLabelledSplit
import FocusCasesMarkPersistence
import FocusCasesEditedClosures

noncomputable section
namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology

variable {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)

theorem centralPrivateTrace_early_eq_multiShortcut :
    C.centralPrivateTrace false =
      multiShortcut K E.a (E.D.cut C.i).1 (E.D.earlierSites C.i) E.D.cut := by
  change E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
    edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1=_
  exact E.D.early_closed_editedSource C.site

theorem centralPrivateTrace_late_eq_multiShortcut :
    C.centralPrivateTrace true =
      multiShortcut K (E.D.cut C.i).2 E.b (E.D.laterSites C.i) E.D.cut := by
  change E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
    edge (K.curve E.b) (K.curve (E.D.cut C.i).2) '' Icc 0 1=_
  exact E.D.late_closed_editedSource C.site (E.times.2.1.trans E.times.2.2.1).le

theorem central_physical_split_from_frequent_good_cuts
    (np : ¬LiesInPlane K)
    (leftSimple : simpleClosure K E.a (E.D.cut C.i).1)
    (rightSimple : simpleClosure K (E.D.cut C.i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1)
      (closedArc K (E.D.cut C.i).2 E.b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve (E.D.cut C.i).2) (K.curve E.b) '' Icc 0 1) T)
    (rooms : ∀ j∈E.D.sites, j≠C.i → E.D.room j⊆T)
    (frequent : ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
        PhysicalWall.EverySpectatorEditSplits K C.i E z)
    (caps : ∀ (e : Bool) (t : Time), C.endCap E.b (face e) t =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (t : ℝ))
    (clear : ∀ u∈Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  have fixed := FocusCases.event_mark_spectator_splittings np E C.site
    leftSimple rightSimple apart closedT leftClear rightClear rooms frequent
  have edited := fixed (E.D.laterSites C.i) (E.D.earlierSites C.i)
    (fun j hj => Finset.mem_filter.mp hj) (fun j hj => Finset.mem_filter.mp hj)
  have privateSplit : SphereSeparated (C.centralPrivateTrace true) (C.centralPrivateTrace false) := by
    rw [C.centralPrivateTrace_late_eq_multiShortcut,C.centralPrivateTrace_early_eq_multiShortcut]
    exact edited
  exact C.central_smoothing_split_of_private_closures_label true caps privateSplit clear

theorem physical_resolutions_split_from_frequent_good_cuts
    (np : ¬LiesInPlane K)
    (leftSimple : simpleClosure K E.a (E.D.cut C.i).1)
    (rightSimple : simpleClosure K (E.D.cut C.i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1)
      (closedArc K (E.D.cut C.i).2 E.b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve (E.D.cut C.i).2) (K.curve E.b) '' Icc 0 1) T)
    (rooms : ∀ j∈E.D.sites, j≠C.i → E.D.room j⊆T)
    (frequent : ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
        PhysicalWall.EverySpectatorEditSplits K C.i E z)
    (caps : ∀ (e : Bool) (t : Time), C.endCap E.b (face e) t =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (t : ℝ))
    (clear : ∀ u∈Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior) :
    ∃ (Q : Space ≃ₜ Space) (r x y : ℝ), 0<r ∧ x∈Ioo E.p E.b ∧ y∈Ioo E.b E.q ∧
      IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
      MapsTo Q (C.componentTrace E.b true) (ball 0 r) ∧
      MapsTo Q (C.componentTrace E.b false) (closedBall 0 r)ᶜ ∧
      ∀ s∈({x,y}:Set ℝ), MapsTo Q (C.componentTrace s true) (ball 0 r) ∧
        MapsTo Q (C.componentTrace s false) (closedBall 0 r)ᶜ ∧
        bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          C.componentTrace s false ∪ C.componentTrace s true := by
  obtain ⟨Q,r,rp,inside,outside⟩ := C.central_physical_split_from_frequent_good_cuts np
    leftSimple rightSimple apart closedT leftClear rightClear rooms frequent caps clear
  have near := C.fixed_sphere_near_event_label true Q r inside outside
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have left : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds pb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have right : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds bq).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,lx⟩ := (left.and (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y,hy,ry⟩ := (right.and (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨Q,r,x,y,rp,hx,hy,E.before x hx,E.after y hy,inside,outside,?_⟩
  intro s hs
  rcases hs with eq|eq
  · change s=x at eq
    subst s
    exact ⟨lx.1,lx.2.1,lx.2.2 hx.2.ne⟩
  · change s=y at eq
    subst s
    exact ⟨ry.1,ry.2.1,ry.2.2 hy.1.ne'⟩

end Trefoil.Tangle.MarkedCrossingChart
