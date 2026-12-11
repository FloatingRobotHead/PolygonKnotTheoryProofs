import TrexagonCompat
import SourceGraph
import SourceDisk

namespace TrexagonTransfer.SourceText
open Set Filter Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart PlanarBand PlanarBand.Direct
open private unpuncture moveFlat from SourceGraph
open private small_prefix from ArcParameters
open private rail_affine from IntervalSource
open private ends rails from PolygonalBandModel
noncomputable section

noncomputable def SegmentCarrier (K : Set Space) : Prop :=
  ∃ (ι : Type) (a b : ι → Space), LocallyFinite (fun i => segment ℝ (a i) (b i)) ∧
    K = ⋃ i, segment ℝ (a i) (b i)

theorem segmentCarrier_iff_of_compact {K : Set Space} (c : IsCompact K) :
    SegmentCarrier K ↔ FiniteSegments K := by
  classical
  constructor
  · rintro ⟨ι,a,b,loc,cover⟩
    have fin : (univ : Set ι).Finite := by
      apply (loc.finite_nonempty_inter_compact c).subset
      intro i _
      have vertex := left_mem_segment ℝ (a i) (b i)
      exact ⟨_,vertex,cover ▸ mem_iUnion.mpr ⟨i,vertex⟩⟩
    letI : Fintype ι := fintypeOfFiniteUniv fin
    let e := (Fintype.equivFin ι).symm
    refine ⟨_,a ∘ e,b ∘ e,?_⟩
    rw [cover]
    ext x
    simp only [mem_iUnion,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨e.symm i,by simpa using! h⟩,fun ⟨j,h⟩ => ⟨e j,h⟩⟩
  · rintro ⟨n,a,b,cover⟩
    exact ⟨Fin n,a,b,locallyFinite_of_finite _,cover⟩

noncomputable def SetwiseArcRepair : Prop :=
  ∀ (f : Time → Space), IsEmbedding f → FlatInterval f →
    (∀ t, t ≠ mid → LinePLAt f univ t) →
    ∀ U : Set Space, IsOpen U → f mid ∈ U →
    ∃ J : Space ≃ₜ Space, EqOn J id Uᶜ ∧ SegmentCarrier (range (J ∘ f))

theorem setwise_of_parametrized_repair (repair : IsolatedArcRepair) : SetwiseArcRepair := by
  intro f ef flat away U op inside
  obtain ⟨J,fixed,ambient,atCenter⟩ := repair f ef flat away U op inside
  refine ⟨J,fixed,(segmentCarrier_iff_of_compact (isCompact_range (J.continuous.comp ef.continuous))).mpr
    (finite_segments_of_PL (compact_PL (fun t => ?_)))⟩
  by_cases eq : t = mid
  · exact eq ▸ atCenter
  · exact linePL_comp ef.continuous (away t eq) (ambient (f t) (fun h => eq (ef.injective h)))

noncomputable def SetwiseIntervalStraightening : Prop :=
  ∀ (q : Time → Space), IsEmbedding q → FlatInterval q →
    ∀ (d : ℝ), 0 < d → d < 1/2 →
    (∃ (a b : Space), ∀ t : Time, t.val ≤ d → q t = a+t.val • b) →
    (∃ (a b : Space), ∀ t : Time, 1-d ≤ t.val → q t = a+t.val • b) →
    ∀ U : Set Space, IsOpen U → (∀ t : Time, d ≤ t.val → t.val ≤ 1-d → q t ∈ U) →
      ∃ H : Space ≃ₜ Space, EqOn H id Uᶜ ∧ FiniteSegments (range (H ∘ q))

theorem setwise_interval_of_cube (cube : CernavskiiCubeCorollary) (repair : SetwiseArcRepair) :
    SetwiseIntervalStraightening := by
  intro q emb flat d pos small left right U op inside
  have midIn : q mid ∈ U := inside mid (le_of_lt small) (by change (1:ℝ)/2 ≤ 1-d; linarith)
  have sub : q '' inner d CubeShape.line ⊆ U := by
    rintro x ⟨t,ht,rfl⟩
    exact inside t ht.1 ht.2
  obtain ⟨H,fix,off⟩ := cube CubeShape.line q ⟨emb,flatLine_of_global flat⟩ d pos small
    (collarPL small left right) U (op.mem_nhdsSet.mpr sub)
  let f := H ∘ q
  have ef : IsEmbedding f := H.isEmbedding.comp emb
  have pl (t : Time) (nt : t ≠ mid) : LinePLAt f univ t := unpuncture nt (off t nt)
  let p := f mid
  have pIn : p ∈ U := by
    by_contra bad
    have back : H p = p := fix bad
    exact bad ((H.injective (show H (q mid) = H p from back.symm)) ▸ midIn)
  obtain ⟨J,jfix,carrier⟩ := repair f ef (moveFlat H flat) pl U op pIn
  refine ⟨H.trans J,fun z hz => by simpa [Homeomorph.trans_apply,fix hz] using! jfix hz,?_⟩
  exact (segmentCarrier_iff_of_compact (isCompact_range (J.continuous.comp ef.continuous))).mp carrier

theorem supported_of_setwise_interval (source : SetwiseIntervalStraightening) : SupportedIntervalWith FiniteSegments := by
  intro x ex belongs start finish U op interior
  obtain ⟨T,toRound⟩ := belongs
  obtain ⟨h,a,b,c,d,h0,h1,linear0,linear1⟩ := linear_end_parameters x ex start finish
  let q := x ∘ h
  have emb := ex.comp h.isEmbedding
  have same : range q = range x := by rw [show q=x ∘ h from rfl,range_comp,h.surjective.range_eq,image_univ]
  have flat := flat_of_round_arc q emb T (same.symm ▸ toRound)
  obtain ⟨l,lp,_,left⟩ := small_prefix linear0
  let R := unitInterval.symmHomeomorph
  have toOne : Tendsto R (𝓝 (0:Time)) (𝓝 1) := by
    simpa only [show R 0=1 from unitInterval.symm_zero] using! R.continuous.tendsto 0
  obtain ⟨r,rp,_,right⟩ := small_prefix (toOne.eventually linear1)
  let m := min l.val (min r.val (1/4:ℝ))
  have pos : 0 < m := lt_min (show 0<l.val from lp) (lt_min (show 0<r.val from rp) (by norm_num))
  have less : m < 1/2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨H,fix,segments⟩ := source q emb flat m pos less
    ⟨packLinear (a,1),packLinear (b,0),fun t ht => (left t (ht.trans (min_le_left _ _))).trans (rail_affine _ _ _ _)⟩
    ⟨packLinear (c,0),packLinear (d,0),fun t ht => by
      have small : R t ≤ r := by
        change 1-t.val ≤ r.val
        have bound : m ≤ r.val := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have eq := right (R t) small
      change x (h (R (R t))) = packLinear (c+d*(R (R t)).val,0) at eq
      rw [show R (R t)=t from unitInterval.symm_symm t] at eq
      exact eq.trans (rail_affine _ _ _ _)⟩ U op (fun t lo hi =>
      interior (h t) (fun eq => by
        have ht := h.injective (eq.trans h0.symm); subst t; exact (not_le.mpr pos) lo)
        (fun eq => by
          have ht := h.injective (eq.trans h1.symm); subst t; change (1:ℝ)≤1-m at hi; linarith))
  rw [range_comp,same] at segments
  exact ⟨H,fix,segments⟩

theorem polygonal_model_of_setwise (source : SupportedIntervalWith FiniteSegments) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {a : Bool → CircleMap} {i : Bool} (s : StandardBandSum S (J ∘ coord) a i)
    (near : RailNeighborhood S J) :
    ∃ G : Space ≃ₜ Space, (∀ p, G ((J ∘ coord) p) = rectangle p) ∧
      (∀ e, FiniteSegments (G '' range (a e))) ∧ FiniteSegments (G '' S) := by
  obtain ⟨G,X,frame,still,moved⟩ := straightened_frame source J s near
  refine ⟨G,still,?_,?_⟩
  · intro e
    rw [frame.components e,image_union]
    exact (moved e).union (by
      rw [←range_comp]
      change FiniteSegments (range (fun u : Time => G ((J ∘ coord) (face e,u))))
      simpa only [still] using! ends (face e))
  · rw [frame_sum_decomposition frame,image_union,image_union,←image_comp]
    have eq : G ∘ (J ∘ coord) = rectangle := funext still
    rw [eq]
    exact rails.union ((moved false).union (moved true))

end
end TrexagonTransfer.SourceText
