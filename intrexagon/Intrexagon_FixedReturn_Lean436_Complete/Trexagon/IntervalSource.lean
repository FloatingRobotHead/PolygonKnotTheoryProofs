import TrexagonCompat
import ArcFlatness
import IntervalPL

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Filter Topology Trefoil Trefoil.Tangle
noncomputable section
open private small_prefix from ArcParameters

noncomputable def LocalIntervalStraightening : Prop :=
  ∀ (q : Time → Space), IsEmbedding q → FlatInterval q →
    ∀ (d : ℝ), 0 < d → d < 1/2 →
    (∃ (a b : Space), ∀ t : Time, t.val ≤ d → q t = a+t.val • b) →
    (∃ (a b : Space), ∀ t : Time, 1-d ≤ t.val → q t = a+t.val • b) →
    ∀ U : Set Space, IsOpen U → (∀ t : Time, d ≤ t.val → t.val ≤ 1-d → q t ∈ U) →
      ∃ H : Space ≃ₜ Space, EqOn H id Uᶜ ∧ IntervalPL (H ∘ q)

private theorem rail_affine (a b t : ℝ) (z : ℂ) :
    packLinear (a+b*t,z) = packLinear (a,z) + t • packLinear (b,0) := by
  rw [←packLinear.map_smul,←packLinear.map_add]
  apply congrArg packLinear
  exact Prod.ext (by change a+b*t=a+t*b; ring) (by simp)

theorem polygonal_from_local_interval (source : LocalIntervalStraightening) : SupportedIntervalWith FiniteSegments := by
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
  have poly := finite_segments_of_PL segments
  rw [range_comp,same] at poly
  exact ⟨H,fix,poly⟩

theorem supported_from_local_interval (source : LocalIntervalStraightening) : SupportedInterval := by
  intro x ex circle left right U openU middle
  obtain ⟨H,fix,segments⟩ := polygonal_from_local_interval source x ex circle left right U openU middle
  exact ⟨H,fix,segments.polyhedral⟩

theorem b07_from_interval_source (source : LocalIntervalStraightening) (band : PolyhedralBandSphere) :
    B07SpanSupply := b07_from_intervals_and_sphere (supported_from_local_interval source) band

theorem theorem_one_from_interval_source (source : LocalIntervalStraightening) (band : PolyhedralBandSphere) :
    Manuscript.ManuscriptClaim := manuscript_of_B07 (b07_from_interval_source source band)

end
end TrexagonTransfer.PlanarBand.Direct
