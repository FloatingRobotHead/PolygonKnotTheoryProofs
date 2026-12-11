import TrexagonCompat
import Trefoil.StationaryEventRooms
import Trefoil.CurvedRulingSelection

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9 Chunk9.Integration PhysicalWall
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ} {n : ℕ} {P : StationaryResolutionCube K a t n}

structure StationaryAccessibleSite (B : StationaryBands P) (w : Fin n → Bool) (j : Fin n) where
  marks : Marks
  planeCut : GoodCut K
  privateCut : PrivateCut K marks.1.1 marks.1.2 marks.2.1 marks.2.2 planeCut
  map : Space ≃ₜ Space
  circle : Bool → AddCircle (3:ℝ) → Space
  embedded : ∀ e, Topology.IsEmbedding (circle e)
  early : map '' closedArc K marks.1.1 marks.1.2 = range (circle false)
  late : map '' closedArc K marks.2.1 marks.2.2 = range (circle true)
  surgery :
    bandSmoothing (P.diagram.switchBand j B.width (SourceBumps.corner P.amplitude w j))
      (P.diagram.resolve P.amplitude w) = range (circle false) ∪ range (circle true)

noncomputable def StationaryAccessibleSite.roomUnion {B : StationaryBands P} {w : Fin n → Bool} {j : Fin n}
    (A : StationaryAccessibleSite B w j) (G : StationaryRoomProtection P)
    (J : Set (Fin n)) (late : Bool) : Set Space :=
  ⋃ k∈J, ⋃ (_ : if late then G.fraction k<G.fraction j else G.fraction j<G.fraction k),
    A.map.symm '' closure (P.diagram.room k)

noncomputable def StationaryAccessibleSite.clears {B : StationaryBands P} {w : Fin n → Bool} {j : Fin n}
    (A : StationaryAccessibleSite B w j) (G : StationaryRoomProtection P) : Prop :=
  ∀ J : Set (Fin n), (∀ k∈J, j<k) →
    Disjoint (AlignedCut.sweep (K.curve A.marks.2.2) (A.roomUnion G J true))
      (closedArc K A.marks.1.1 A.marks.1.2 ∪ A.roomUnion G J false) ∧
    Disjoint (AlignedCut.sweep (K.curve A.marks.2.2) (closedArc K A.marks.2.1 A.marks.2.2))
      (A.roomUnion G J false)

theorem stationary_clearance_for_identifications (G : StationaryRoomProtection P)
    (B : StationaryBands P) (w : Fin n → Bool) (j : Fin n) :
    ∀ᶠ z : Marks in 𝓝 ((a,P.diagram.site j),(P.diagram.site j,t)),
      ∀ A : StationaryAccessibleSite B w j, A.marks=z →
      (∀ k, j<k → ∀ y∈closure (P.diagram.room k), dist (A.map.symm y) y≤G.margin) →
      A.clears G := by
  filter_upwards [G.swept_rooms j] with z safe
  rintro A rfl bounded J later
  exact safe A.map J (fun k hk _ => bounded k (later k hk))

open private envelope_disjoint arc_nonempty from PhysicalSpectatorTransfer

theorem StationaryAccessibleSite.protected_surgery {G : StationaryRoomProtection P}
    {B : StationaryBands P} {w : Fin n → Bool} {j : Fin n} (A : StationaryAccessibleSite B w j)
    (nh : ¬HasTrefoilHexagon K) (clear : A.clears G) (J : Set (Fin n)) (later : ∀ k∈J, j<k) :
    ∃ W : Space ≃ₜ Space, ∃ r>0,
      SeparatedSmoothing W r (bandSmoothing (P.diagram.switchBand j B.width (SourceBumps.corner P.amplitude w j))
        (P.diagram.resolve P.amplitude w)) ∧
      ∀ k∈J, (G.fraction k<G.fraction j → MapsTo W (closure (P.diagram.room k)) (ball 0 r)) ∧
        (G.fraction j<G.fraction k → MapsTo W (closure (P.diagram.room k)) (closedBall 0 r)ᶜ) := by
  obtain ⟨ε,_,safe,_⟩ := G.clearance j
  have comp (k : Fin n) (hk : k∈J) : IsCompact (closure (P.diagram.room k)) := by
    apply ((tube_compact K a t (Ico 0 (G.fraction j)) ε).union
      (tube_compact K a t (Ioc (G.fraction j) 1) ε)).of_isClosed_subset isClosed_closure
    intro x hx
    have ne := (later k hk).ne'
    have dirs := safe k ne x hx x (by simpa using! G.positive.le)
    exact (lt_or_gt_of_ne (G.distinct.ne ne)).imp dirs.1 dirs.2
  have compactRoom (e : Bool) : IsCompact (A.roomUnion G J e) := by
    apply J.toFinite.isCompact_biUnion
    intro k hk
    by_cases predicate : if e then G.fraction k<G.fraction j else G.fraction j<G.fraction k
    · simpa [predicate] using! (comp k hk).image A.map.symm.continuous
    · simp [predicate]
  obtain ⟨sweepRooms,sweepArc⟩ := clear J later
  obtain ⟨T,r,pos,late,early⟩ := protected_replacements_split_from_last A.privateCut nh
    (compactRoom true) (compactRoom false) Subset.rfl Subset.rfl sweepRooms sweepArc
    ((compact_source_loop ..).union (compactRoom true)) ((compact_source_loop ..).union (compactRoom false))
    ((arc_nonempty ..).mono subset_union_left) (envelope_disjoint A.privateCut.disjointLoops.symm sweepRooms sweepArc)
  refine ⟨A.map.symm.trans T,r,pos,?_,?_⟩
  · refine ⟨A.circle true,A.circle false,A.embedded true,A.embedded false,?_,?_,?_⟩
    · exact A.surgery.trans (union_comm ..)
    · intro x hx
      rw [←A.late] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact late (Or.inl (by simpa only [Homeomorph.symm_apply_apply] using! hy :
        A.map.symm (A.map y)∈closedArc K A.marks.2.1 A.marks.2.2))
    · intro x hx
      rw [←A.early] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact early (Or.inl (by simpa only [Homeomorph.symm_apply_apply] using! hy :
        A.map.symm (A.map y)∈closedArc K A.marks.1.1 A.marks.1.2))
  intro k hk
  exact ⟨fun lt x hx => late (Or.inr (mem_iUnion₂.mpr
    ⟨k,hk,mem_iUnion.mpr ⟨lt,mem_image_of_mem _ hx⟩⟩)),fun lt x hx => early (Or.inr (mem_iUnion₂.mpr
    ⟨k,hk,mem_iUnion.mpr ⟨lt,mem_image_of_mem _ hx⟩⟩))⟩

structure StationaryMatchedSwitch (B : StationaryBands P) (j : Fin n) (u v : Fin n → Bool) where
  window : CrossingWindow K
  sameAnchor : window.a=a
  chart : MarkedCrossingChart window
  sameSite : chart.i=P.diagram.site j
  first : Bool
  split : SphereSeparated (range (chart.smoothingCircle window.b first))
    (range (chart.smoothingCircle window.b (!first)))
  leftTime : ℝ
  rightTime : ℝ
  left_regular : leftTime∈Ioo window.p window.b
  right_regular : rightTime∈Ioo window.b window.q
  reversed : Bool
  motion : Bool → Time → Space ≃ₜ Space
  forward : ∀ e, Continuous (fun z : Time × Space => motion e z.1 z.2)
  inverse : ∀ e, Continuous (fun z : Time × Space => (motion e z.1).symm z.2)
  start : ∀ e x, motion e 0 x=x
  knots_and_bands : ∀ e : Bool,
    let s := if e then rightTime else leftTime
    let bits := if e=reversed then u else v
    let band := P.diagram.switchBand j B.width (SourceBumps.corner P.amplitude bits j)
    motion e 1 '' (P.diagram.resolve P.amplitude bits)=window.D.family s ∧
    motion e 1 '' range band=range (chart.box s ∘ chordBand (chart.height s)) ∧
    motion e 1 '' (band '' {z | z.1=0 ∨ z.1=1})=
      (chart.box s ∘ chordBand (chart.height s)) '' {z | z.1=0 ∨ z.1=1}

theorem StationaryMatchedSwitch.surgery_image {B : StationaryBands P} {j : Fin n} {u v : Fin n → Bool}
    (M : StationaryMatchedSwitch B j u v) (e : Bool) :
    let s := if e then M.rightTime else M.leftTime
    let bits := if e=M.reversed then u else v
    let b := P.diagram.switchBand j B.width (SourceBumps.corner P.amplitude bits j)
    M.motion e 1 '' bandSmoothing b (P.diagram.resolve P.amplitude bits) =
      bandSmoothing (M.chart.box s ∘ chordBand (M.chart.height s)) (M.window.D.family s) := by
  obtain ⟨knot,band,caps⟩ := M.knots_and_bands e
  dsimp only
  unfold bandSmoothing
  rw [image_union,image_diff (M.motion e 1).injective,knot,band,caps]

theorem StationaryMatchedSwitch.same_status {B : StationaryBands P} {j : Fin n} {u v : Fin n → Bool}
    (M : StationaryMatchedSwitch B j u v) (D : ContactRuling K a t)
    (ordinary : OrdinarySplitComparison M.window) :
    IsUnknot (P.diagram.resolve P.amplitude u) ↔ IsUnknot (P.diagram.resolve P.amplitude v) := by
  let E := M.window
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  have fan (s) (hs : s∈Ioo E.p E.q) : Nonempty (Slide.SourceFan K E.a s) := by
    rw [show E.a=a from M.sameAnchor]
    apply D.fans
    rw [←M.sameAnchor]
    exact ⟨aL.trans (Lp.trans hs.1),hs.2.trans (qR.trans Ra)⟩
  have near (s) (hs : s∈Ioo E.p E.q) (sb : s≠E.b) := E.D.regular_motion E.anchor Ra
    ⟨(Lp.trans hs.1).le,(hs.2.trans qR).le⟩ (fan s hs).some (mt (E.isolated s hs).mp sb)
  obtain ⟨h,hp,cmp⟩ := ordinary M.chart (fan E.b ⟨pb,bq⟩).some M.first M.split
  have li : Ioo (E.b-h) E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT (sub_lt_self _ hp)
  have ri : Ioo E.b (E.b+h)∈𝓝[>] E.b := Ioo_mem_nhdsGT (lt_add_of_pos_right _ hp)
  have lr : Ioo E.p E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT pb
  have rr : Ioo E.b E.q∈𝓝[>] E.b := Ioo_mem_nhdsGT bq
  obtain ⟨l,hl,pl⟩ := (Filter.Eventually.and li lr).exists
  obtain ⟨r,hr,qr⟩ := (Filter.Eventually.and ri rr).exists
  have L := family_motion_on_connected E.D.family isPreconnected_Ioo
    (fun x (hx : x∈Ioo E.p E.b) => near x ⟨hx.1,hx.2.trans bq⟩ hx.2.ne) M.left_regular pl
  have R := family_motion_on_connected E.D.family isPreconnected_Ioo
    (fun x (hx : x∈Ioo E.b E.q) => near x ⟨pb.trans hx.1,hx.2⟩ hx.1.ne') M.right_regular qr
  have iden (e : Bool) : AmbientIsotopic (P.diagram.resolve P.amplitude (if e=M.reversed then u else v))
      (E.D.family (if e then M.rightTime else M.leftTime)) :=
    ⟨M.motion e,M.forward e,M.inverse e,M.start e,(M.knots_and_bands e).1⟩
  have transport {S T : Set Space} (A : AmbientIsotopic S (E.D.family l)) (Z : AmbientIsotopic T (E.D.family r)) :
      IsUnknot S ↔ IsUnknot T :=
    ⟨fun y => Z.trans ((cmp l hl r hr).mp (A.symm.trans y)),
     fun y => A.trans ((cmp l hl r hr).mpr (Z.symm.trans y))⟩
  cases rev : M.reversed
  · exact transport ((by simpa [rev] using! iden false : AmbientIsotopic _ _).trans L)
      ((by simpa [rev] using! iden true : AmbientIsotopic _ _).trans R)
  · exact (transport ((by simpa [rev] using! iden false : AmbientIsotopic _ _).trans L)
      ((by simpa [rev] using! iden true : AmbientIsotopic _ _).trans R)).symm

structure StationaryCubeComparisons (G : StationaryRoomProtection P) (B : StationaryBands P) where
  accessible : Fin n → Bool
  smoothing : ∀ j, StationaryAccessibleSite B accessible j
  clearance : ∀ j, (smoothing j).clears G
  switches : ∀ (j : Fin n) (u v : Fin n → Bool), u j≠v j →
    (∀ k, k≠j → u k=v k) → (∀ k, u k≠accessible k → k≠j → j.val<k.val) →
    Nonempty (StationaryMatchedSwitch B j u v)

noncomputable def SectionD (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∃ n, ∃ P : StationaryResolutionCube K a t n, ∃ G : StationaryRoomProtection P,
    ∃ B : StationaryBands P, ∃ X : StationaryCubeComparisons G B,
      ∀ η>0, ∃ l∈Ioo (t-η) t, ∃ r∈Ioo t (t+η),
        AmbientIsotopic (shortcut K a l) (P.diagram.resolve P.amplitude (P.diagram.physicalBits l)) ∧
        AmbientIsotopic (shortcut K a r) (P.diagram.resolve P.amplitude (P.diagram.physicalBits r)) ∧
        ∀ (j : Fin n) (u v : Fin n → Bool), u j≠v j →
          (∀ k, k≠j → u k=v k) → (∀ k, u k≠X.accessible k → k≠j → j.val<k.val) →
          (IsUnknot (P.diagram.resolve P.amplitude u) ↔ IsUnknot (P.diagram.resolve P.amplitude v))

theorem stationary_physical_alternatives (D : ContactRuling K a t) (fixed : FixedFocalHits D.tracking)
    (sel : Selected K a t i) (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (models : StationarySiteModels K a t) :
    ∃ n, ∃ P : StationaryResolutionCube K a t n, ∃ G : StationaryRoomProtection P, ∃ B : StationaryBands P,
      Nonempty (StationaryCubeComparisons G B) ∨
        (¬Nonempty (StationaryCubeComparisons G B) ∧
         ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E ∧ ∃ S : StationaryEventSphere E i,
           ∀ᶠ s in 𝓝[<] E.b, MissingPhysicalSpan S.chart S.W S.radius s) := by
  have aligned := (stationary_order_or_trefoil_of_models sel models).resolve_right nh
  obtain ⟨n,P,⟨G⟩,⟨B⟩⟩ := stationary_banded_cube D fixed sel aligned
  refine ⟨n,P,G,B,?_⟩
  by_cases matched : Nonempty (StationaryCubeComparisons G B)
  · exact .inl matched
  right
  obtain ⟨δ,dp,all⟩ := stationary_event_spheres P D sel kn nh aligned
  obtain ⟨j,hj⟩ : i∈range P.diagram.site := P.diagram.covers.symm ▸ sel.active
  refine ⟨matched,?_⟩
  intro ε ep
  obtain ⟨E,loc⟩ := sel.loss (min ε δ) (lt_min ep dp)
  have atSite : LocalizedLoss K a t (P.diagram.site j) δ E := hj.symm ▸ loc.mono (min_le_right ..)
  obtain ⟨S⟩ : Nonempty (StationaryEventSphere E i) := hj ▸ all j E atSite
  exact ⟨E,loc.mono (min_le_left ..),S,S.missing_spans⟩

theorem sectionD_of_ordinary_comparison (ordinary : ∀ E : CrossingWindow K, OrdinarySplitComparison E)
    (D : ContactRuling K a t) (fixed : FixedFocalHits D.tracking) (sel : Selected K a t i)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K) (models : StationarySiteModels K a t) :
    SectionD K a t := by
  obtain ⟨n,P,G,B,choice⟩ := stationary_physical_alternatives D fixed sel kn nh models
  have matched := choice.resolve_right (by
    rintro ⟨_,fails⟩
    obtain ⟨E,_,S,_⟩ := fails 1 one_pos
    exact S.contradicts_comparison (ordinary E.toCrossingWindow))
  obtain ⟨X⟩ := matched
  refine ⟨n,P,G,B,X,?_⟩
  intro η hp
  obtain ⟨l,hl,r,hr,_,_,left,right⟩ := P.both_shortcuts sel hp
  refine ⟨l,hl,r,hr,left,right,?_⟩
  intro j u v diff agree order
  obtain ⟨M⟩ := X.switches j u v diff agree order
  exact M.same_status D (ordinary M.window)

theorem SectionD.stationaryCharts (done : SectionD K a t) : StationaryCharts K a t := by
  obtain ⟨n,P,G,B,X,all⟩ := done
  apply stationaryCharts_of_packets
  intro η hp
  obtain ⟨l,hl,r,hr,left,right,edges⟩ := all η hp
  exact ⟨⟨l,r,hl,hr,n,P.diagram.resolve P.amplitude,_,_,X.accessible,left,right,edges⟩⟩

theorem sectionD_of_spanning_spheres (B : SplitResolutionSpanningSpheres)
    (D : ContactRuling K a t) (fixed : FixedFocalHits D.tracking) (sel : Selected K a t i)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K) (models : StationarySiteModels K a t) :
    SectionD K a t :=
  sectionD_of_ordinary_comparison (fun E => ordinarySplitComparison_of_spheres
    (fun C e => (compatible_slice_spheres_iff C e).mpr (B.on_window E C e))) D fixed sel kn nh models

theorem stationary_chart_supply_of_B_and_D02 (ordinary : ∀ (K : AnalyticKnot) (E : CrossingWindow K),
    OrdinarySplitComparison E) (siteModels : StationaryModelSupply) : StationaryChartSupply Facts := by
  intro K a t i kn nh sel _ facts
  obtain ⟨D,rank,fixed⟩ := stationary_data facts
  exact (sectionD_of_ordinary_comparison (ordinary K) D fixed sel kn nh
    (siteModels K a t i D kn nh sel (facts_goodPlane facts) (facts_multiple facts) rank fixed)).stationaryCharts

theorem selected_cases_with_sectionD (ordinary : ∀ E : CrossingWindow K, OrdinarySplitComparison E)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K) :
    ∃ (a t i : ℝ) (D : ContactRuling K a t), Selected K a t i ∧ GoodPlaneAnchor K a ∧
      (∃ j∈physicalSites K a t, j≠i) ∧
      ((rulingDet K D.tracking.endpoint a≠0 ∧ (∀ x, ¬FocalCoordinate K D.tracking.endpoint a x)) ∨
       (rulingDet K D.tracking.endpoint a=0 ∧ FixedFocalHits D.tracking ∧ SectionD K a t) ∨
       (rulingDet K D.tracking.endpoint a=0 ∧ Nonempty (RegressionHit D.tracking))) := by
  obtain ⟨a,t,i,D,sel,good,multiple,rank|stationary|moving⟩ := selected_cases_with_stationary_model K kn nh
  · exact ⟨a,t,i,D,sel,good,multiple,.inl rank⟩
  · obtain ⟨rank,fixed,models⟩ := stationary
    exact ⟨a,t,i,D,sel,good,multiple,.inr (.inl ⟨rank,fixed,sectionD_of_ordinary_comparison
      ordinary D fixed sel kn nh models⟩)⟩
  · exact ⟨a,t,i,D,sel,good,multiple,.inr (.inr moving)⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
