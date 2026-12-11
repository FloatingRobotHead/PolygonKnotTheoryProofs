import TrexagonCompat
import Trefoil.UniformEventCuts
import Trefoil.SingleSiteCornerSplit

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle PhysicalWall
open scoped Topology
open private opposite_sides_disjoint from TransferGeometry
open private closedArc_open_side from Trefoil.SingleSiteCornerSplit
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem event_closures_disjoint_iff (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow) :
    let l := (E.D.cut C.i).1
    let r := (E.D.cut C.i).2
    Disjoint (closedArc K E.a l) (closedArc K r E.b) ↔
      Disjoint (K.curve '' Icc E.a l) (edge (K.curve E.b) (K.curve r) '' Ioo 0 1) ∧
      Disjoint (edge (K.curve l) (K.curve E.a) '' Ioo 0 1) (K.curve '' Icc r E.b) := by
  dsimp only
  obtain ⟨al,li,ir,rl⟩ := E.D.order C.i C.site
  obtain ⟨_,lp,pb,bq,qr,ra⟩ := E.times
  have rb := rl.trans (lp.trans pb)
  have span := bq.trans (qr.trans ra)
  have arcs : Disjoint (K.curve '' Icc E.a (E.D.cut C.i).1) (K.curve '' Icc (E.D.cut C.i).2 E.b) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,eq⟩
    exact curve_distinct_short K (hs.2.trans_lt ((li.trans ir).trans_le hu.1))
      (by linarith [hs.1,hu.2]) eq
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have ind := E.D.transverse C.i C.site E.b ⟨⟨(lp.trans pb).le,(bq.trans qr).le⟩,C.v,hv,C.w,hw,C.crossing⟩
  have sides := (opposite_sides_disjoint hv hw C.crossing ind).mono
    (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)
  rw [closedArc_open_side K al.le,closedArc_open_side K rb.le,disjoint_union_left,
    disjoint_union_right,disjoint_union_right]
  exact ⟨fun h => ⟨h.1.2,h.2.1⟩,fun h => ⟨⟨arcs,h.1⟩,⟨h.2,sides⟩⟩⟩

noncomputable def sourceChord (K : AnalyticKnot) (m : ℝ × ℝ) : Set Space :=
  edge (K.curve m.1) (K.curve m.2) '' Icc 0 1

private theorem close_edges {A B P Q : Space} {ε : ℝ}
    (a : dist A P < ε) (b : dist B Q < ε) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    dist (edge A B u) (edge P Q u) < ε := by
  have x : A-P ∈ ball (0:Space) ε := by simpa [mem_ball,dist_eq_norm] using! a
  have y : B-Q ∈ ball (0:Space) ε := by simpa [mem_ball,dist_eq_norm] using! b
  have both := convex_ball (0:Space) ε x y (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  rw [dist_eq_norm, show edge A B u - edge P Q u = (1-u) • (A-P)+u • (B-Q) by unfold edge; module]
  exact mem_ball_zero_iff.mp both

theorem clear_rooms_off_limiting_chord (span : t < a+1)
    (pick : Marks → ℝ × ℝ) (continuousPick : Continuous pick) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E → ∀ j ∈ E.D.sites,
      K.curve j ∉ sourceChord K (pick ((a,i),(i,t))) →
        Disjoint (sourceChord K (pick (eventMarks E i))) (closure (E.D.room j)) := by
  let m : Marks := ((a,i),(i,t))
  let P (δ j : ℝ) := ∀ E : Event K, LocalizedLoss K a t i δ E →
    K.curve j ∉ sourceChord K (pick m) →
      Disjoint (sourceChord K (pick (eventMarks E i))) (closure (E.D.room j))
  have all : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j ∈ physicalSites K a t, P δ j := by
    apply (finite_physicalSites K a t).eventually_all.mpr
    intro j _
    by_cases on : K.curve j ∈ sourceChord K (pick m)
    · exact .of_forall fun _ _ _ miss => (miss on).elim
    have compact : IsCompact (sourceChord K (pick m)) := isCompact_Icc.image (by unfold edge; fun_prop)
    obtain ⟨d,dp,away⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds on)
    let rad := d/3
    have pos : 0 < rad := by dsimp [rad]; linarith
    have ck := (K.analytic.contDiff (n:=1)).continuous
    have near (f : (ℝ × ℝ) → ℝ) (cf : Continuous f) :
        ∀ᶠ z in 𝓝 m, dist (K.curve (f (pick z))) (K.curve (f (pick m))) < rad :=
      ((ck.comp (cf.comp continuousPick)).continuousAt (x:=m)).eventually (ball_mem_nhds _ pos)
    obtain ⟨s,sp,marks⟩ := event_marks_in_neighborhood (K:=K) span
      ((near Prod.fst continuous_fst).and (near Prod.snd continuous_snd))
    filter_upwards [Ioo_mem_nhdsGT (lt_min sp pos)] with δ small
    intro E loc _
    obtain ⟨left,right⟩ := marks E (loc.mono (small.2.trans_le (min_le_left ..)).le)
    have closed := closure_minimal ((loc.support j).trans ball_subset_closedBall) isClosed_closedBall
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ room
    let X := edge (K.curve (pick m).1) (K.curve (pick m).2) u
    let Y := edge (K.curve (pick (eventMarks E i)).1) (K.curve (pick (eventMarks E i)).2) u
    have xy : dist X Y < rad := (dist_comm Y X) ▸ close_edges left right hu
    have yj : dist Y (K.curve j) ≤ δ := closed room
    have far : X ∈ ball (K.curve j) d := by
      apply (dist_triangle X Y (K.curve j)).trans_lt
      have dr := small.2.trans_le (min_le_right s rad)
      dsimp [rad] at xy dr
      linarith
    exact away far ⟨u,hu,rfl⟩
  obtain ⟨δ,eligible,pos⟩ := (all.and (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin)).exists
  exact ⟨δ,pos,fun E loc j hj => eligible j ((loc.sites j).mp hj) E loc⟩

theorem different_site_cannot_lie_on_both (span : t < a+1)
    (site : i ∈ physicalSites K a t) {j : ℝ} (other : j ∈ physicalSites K a t) (diff : j ≠ i) :
    ¬(K.curve j ∈ sourceChord K (a,i) ∧ K.curve j ∈ sourceChord K (i,t)) := by
  obtain ⟨z,hz,hit⟩ := site.2
  have ne := (curve_distinct_short K (site.1.1.trans site.1.2) span).symm
  have inj : Function.Injective (edge (K.curve a) (K.curve t)) :=
    fun _ _ h => AffineMap.lineMap_injective ℝ ne (by simpa only [AffineMap.lineMap_apply_module,edge] using! h)
  rintro ⟨⟨u,hu,early⟩,⟨v,hv,late⟩⟩
  change edge (K.curve a) (K.curve i) u = K.curve j at early
  change edge (K.curve i) (K.curve t) v = K.curve j at late
  have left : edge (K.curve a) (K.curve t) (u*z) = K.curve j := by
    rw [←early,hit]; unfold edge; module
  have right : edge (K.curve a) (K.curve t) ((1-v)*z+v) = K.curve j := by
    rw [←late,hit]; unfold edge; module
  have same := inj (left.trans right.symm)
  have lo : u*z ≤ z := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hz.1.le]
  have hi : z ≤ (1-v)*z+v := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hz.2.le)]
  have eq : u*z = z := le_antisymm lo (same ▸ hi)
  have points : K.curve i = K.curve j := by rw [hit,←eq]; exact left
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact curve_distinct_short K lt (by linarith [other.1.1,site.1.2]) points
  · exact curve_distinct_short K gt (by linarith [site.1.1,other.1.2]) points.symm

noncomputable def OnChordRoomClear (E : Event K) (i : ℝ) (limiting actual : Set Space) : Prop :=
  ∀ j ∈ E.D.sites, j ≠ i → K.curve j ∈ limiting → Disjoint actual (closure (E.D.room j))

theorem localized_chord_clearance_iff (span : t < a+1) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      let m := eventMarks E i
      (Disjoint (sourceChord K m.1) (spectatorProtection E i) ↔
        OnChordRoomClear E i (sourceChord K (a,i)) (sourceChord K m.1)) ∧
      (Disjoint (sourceChord K m.2) (spectatorProtection E i) ↔
        OnChordRoomClear E i (sourceChord K (i,t)) (sourceChord K m.2)) := by
  obtain ⟨l,lp,early⟩ := clear_rooms_off_limiting_chord (K:=K) (i:=i) span Prod.fst continuous_fst
  obtain ⟨r,rp,late⟩ := clear_rooms_off_limiting_chord (K:=K) (i:=i) span Prod.snd continuous_snd
  refine ⟨min l r,lt_min lp rp,?_⟩
  intro E loc
  have iffClear (S T : Set Space) (off : ∀ j ∈ E.D.sites, K.curve j ∉ S → Disjoint T (closure (E.D.room j))) :
      Disjoint T (spectatorProtection E i) ↔ OnChordRoomClear E i S T := by
    constructor
    · intro clear j mem diff _
      exact clear.mono_right (fun _ h => mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨diff,mem⟩,h⟩)
    · intro inside
      apply disjoint_left.mpr
      intro x hx protectedPoint
      obtain ⟨j,hj,room⟩ := mem_iUnion₂.mp protectedPoint
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hj
      by_cases on : K.curve j ∈ S
      · exact disjoint_left.mp (inside j mem diff on) hx room
      · exact disjoint_left.mp (off j mem on) hx room
  exact ⟨iffClear _ _ (early E (loc.mono (min_le_left ..))),iffClear _ _ (late E (loc.mono (min_le_right ..)))⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
