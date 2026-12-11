import TrexagonCompat
import Trefoil.SingleSiteCornerSplit
import Trefoil.SingleSiteChartTrace
import Trefoil.AsymmetricSmoothing
import MarkedChordSplitNeighborhood
import MarkedChordLoss
import Trefoil.BandTwistLocalization

namespace Trefoil.Tangle.MarkedCrossingChart
open Set OneHole OneHole.Extraction

theorem sourceWithConnector_eq_corners {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E) :
    let P := K.curve (E.D.cut C.i).1
    let Q := K.curve (E.D.cut C.i).2
    let A := K.curve E.a
    let B := K.curve E.b
    let X := edge P Q C.v
    C.sourceWithConnector false = K.curve '' Icc E.a (E.D.cut C.i).1 ∪
      cornerWithFeet X A P (C.radius/C.w) (C.radius/C.v) ∧
    C.sourceWithConnector true = K.curve '' Icc (E.D.cut C.i).2 E.b ∪
      cornerWithFeet X B Q (C.radius/(1-C.w)) (C.radius/(1-C.v)) := by
  obtain ⟨_,pf,af,qf,bf⟩ := C.central_attachment_fractions
  have fm (e) : C.fixedMark E.b (face e) ∈ Ioo (0:ℝ) 1 := (C.marks.self_of_nhds (face e)).1
  have gm (e) : C.returnFoot E.b e ∈ Ioo (0:ℝ) 1 := (C.marks.self_of_nhds (face e)).2.1
  have ez (A B : Space) : edge A B 0 = A := by simp [edge]
  have eo (A B : Space) : edge A B 1 = B := by simp [edge]
  have cap (A B : Space) : edge A B '' Icc 0 1 = segment ℝ B A :=
    (segment_eq_image ℝ A B).symm.trans (segment_symm ..)
  dsimp only
  constructor
  · simp only [sourceWithConnector,sourceWithConnectorAt,connectorAlong, Bool.false_eq_true, ↓reduceIte,cornerWithFeet]
    rw [edge_interval _ _ (fm false).1.le,edge_interval _ _ (gm false).1.le,cap,ez,ez,pf,af]
    ac_rfl
  · simp only [sourceWithConnector,sourceWithConnectorAt,connectorAlong, ↓reduceIte,cornerWithFeet]
    rw [edge_interval _ _ (fm true).2.le,edge_interval _ _ (gm true).2.le,cap,eo,eo,qf,bf]
    rw [segment_symm ℝ (edge _ _ _) (K.curve (E.D.cut C.i).2),
      segment_symm ℝ (edge _ _ _) (K.curve E.b)]
    ac_rfl

theorem center_eq_of_hit {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E)
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) v =
      edge (K.curve E.a) (K.curve E.b) w) :
    edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) v := by
  obtain ⟨Y,unique,_⟩ := E.crossing
  have center {k m : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1)
      (eq : edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) k =
        edge (K.curve E.a) (K.curve E.b) m) :
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) k = Y := by
    apply mem_singleton_iff.mp
    rw [← unique]
    exact ⟨mem_iUnion₂.mpr ⟨C.i,C.site,k,hk,rfl⟩,m,hm,eq.symm⟩
  let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
  have marks := C.marks.self_of_nhds mid
  have vf : C.v ∈ Ioo (0:ℝ) 1 := by simpa [mid,C.atEvent.2.1] using! marks.1
  have wf : C.w ∈ Ioo (0:ℝ) 1 := by simpa [mid,C.atEvent.2.2] using! marks.2.1
  exact (center (Ioo_subset_Icc_self vf) (Ioo_subset_Icc_self wf) C.crossing).trans
    (center (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hw) hit).symm

end Trefoil.Tangle.MarkedCrossingChart

namespace Trefoil.OneHole.Extraction
open Set Tangle Filter Metric
open scoped Topology

theorem single_transverse_physical_smoothing_split (K : AnalyticKnot) (noHex : ¬ HasTrefoilHexagon K)
    {a t i : ℝ} (span : t < a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j = i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, C.i = i ∧
        SphereSeparated (range (C.smoothingCircle E.b false)) (range (C.smoothingCircle E.b true)) := by
  obtain ⟨ε,ep,restore⟩ := single_transverse_corner_loops_split_with_clearance K noHex span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc fan
  obtain ⟨C,ci,traces⟩ := MarkedCrossingChart.single_site_chart_circles loc single fan
  subst i
  obtain ⟨_,_,_,_,v,hv,w,hw,hit,clear,corners⟩ := restore E loc
  let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) v
  let S := K.curve '' Icc E.a (E.D.cut C.i).1
  let T := K.curve '' Icc (E.D.cut C.i).2 E.b
  have c := (K.analytic.contDiff (n := 1)).continuous
  have closed : IsClosed (S ∪ T) := (isCompact_Icc.image c).isClosed.union (isCompact_Icc.image c).isClosed
  have frac := C.central_attachment_fractions.1
  obtain ⟨h,hh,H,_,_,_,fix,early,late⟩ := labelled_bridge_motion X _ _ _ _ _ hv hw rfl hit
    (E.D.transverse C.i C.site E.b loc.active.2)
    (frac C.w (by simp)) (frac C.v (by simp)) (frac (1-C.w) (by simp)) (frac (1-C.v) (by simp))
    closed clear
  obtain ⟨D,ρ,rp,sin,tout⟩ := corners h hh
  obtain ⟨first,second⟩ := C.sourceWithConnector_eq_corners
  rw [C.center_eq_of_hit hv hw hit] at first second
  have fs : H 1 '' S = S := by
    simpa using! (image_congr (g := id) (fun x hx => fix 1 x (Or.inl hx)) : H 1 '' S = id '' S)
  have ft : H 1 '' T = T := by
    simpa using! (image_congr (g := id) (fun x hx => fix 1 x (Or.inr hx)) : H 1 '' T = id '' T)
  refine ⟨C,rfl,(H 1).symm.trans D,ρ,rp,?_,?_⟩
  · rw [(traces false).1,first,← early]
    change MapsTo _ (S ∪ H 1 '' _) _
    rw [← fs,← image_union]
    rintro _ ⟨x,hx,rfl⟩; simpa using! sin hx
  · rw [(traces true).1,second,← late]
    change MapsTo _ (T ∪ H 1 '' _) _
    rw [← ft,← image_union]
    rintro _ ⟨x,hx,rfl⟩; simpa using! tout hx

theorem single_transverse_surgeries_split_nearby (K : AnalyticKnot) (noHex : ¬ HasTrefoilHexagon K)
    {a t i : ℝ} (span : t < a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j = i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E.toCrossingWindow) (D : Space ≃ₜ Space) (ρ : ℝ), C.i = i ∧ 0 < ρ ∧
        ∀ᶠ s in 𝓝 E.b, MapsTo D (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
          MapsTo D (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
          (s ≠ E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
            range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) := by
  obtain ⟨ε,ep,result⟩ := single_transverse_physical_smoothing_split K noHex span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc fan
  obtain ⟨C,ci,D,ρ,rp,inside,outside⟩ := result E loc fan
  have center := C.smoothingCircles_trace.self_of_nhds
  rw [(center.1 false).2] at inside
  rw [(center.1 true).2] at outside
  refine ⟨C,D,ρ,ci,rp,?_⟩
  filter_upwards [C.fixed_sphere_near_event D ρ inside outside,C.smoothingCircles_trace] with s safe trace
  rw [(trace.1 false).2,(trace.1 true).2]
  exact safe

theorem single_transverse_split_crossing_pair (K : AnalyticKnot) (noHex : ¬ HasTrefoilHexagon K)
    {a t i : ℝ} (span : t < a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j = i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E.toCrossingWindow) (D : Space ≃ₜ Space) (ρ : ℝ), C.i=i ∧ 0<ρ ∧
      ∀ δ > 0, ∃ x ∈ Ioo (max E.p (E.b-δ)) E.b, ∃ y ∈ Ioo E.b (min E.q (E.b+δ)),
        IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧ C.ExteriorIsotopy x y ∧
        (∀ l r : ℝ, 0<l → l<r → r<1 → LocalizedRibbonTwist (C.height x) (C.height y) l r) ∧
        ∀ s ∈ ({x,y} : Set ℝ), MapsTo D (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
          MapsTo D (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
          bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
            range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) := by
  obtain ⟨ε,ep,result⟩ := single_transverse_surgeries_split_nearby K noHex span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc fan
  obtain ⟨C,D,ρ,ci,pos,safe⟩ := result E loc fan
  refine ⟨C,D,ρ,ci,pos,?_⟩
  intro δ dp
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s| < 1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have lo : ∀ᶠ s in 𝓝[<] E.b, s ∈ Ioo (max E.p (E.b-δ)) E.b :=
    ((eventually_gt_nhds (max_lt pb (sub_lt_self _ dp))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hi : ∀ᶠ s in 𝓝[>] E.b, s ∈ Ioo E.b (min E.q (E.b+δ)) :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (lt_min bq (lt_add_of_pos_right _ dp))).filter_mono nhdsWithin_le_nhds)
  have neg := C.local_tangle.filter_mono (nhdsWithin_mono _ (show Iio E.b ⊆ {E.b}ᶜ from fun _ h => h.ne))
  have plus := C.local_tangle.filter_mono (nhdsWithin_mono _ (show Ioi E.b ⊆ {E.b}ᶜ from fun _ h => h.ne'))
  obtain ⟨x,hx,nx,⟨sx,tx⟩,ext⟩ := (lo.and (neg.and (((small.and safe).and C.common_exterior).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨y,hy,ny,⟨sy,ty⟩,xy⟩ := (hi.and (plus.and (((small.and safe).and ext).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨x,hx,y,hy,E.before x ⟨(le_max_left ..).trans_lt hx.1,hx.2⟩,
    E.after y ⟨hy.1,hy.2.trans_le (min_le_left ..)⟩,xy,?_,?_⟩
  · intro l r hl lr hr
    exact localize_actual_band_twist sx sy (by simpa [not_lt_of_ge hx.2.le] using! nx)
      (by simpa [hy.1] using! ny) hl lr hr
  · intro s hs
    rcases hs with h|h
    · obtain rfl : s=x := h; exact ⟨tx.1,tx.2.1,tx.2.2 hx.2.ne⟩
    · obtain rfl : s=y := h; exact ⟨ty.1,ty.2.1,ty.2.2 hy.1.ne'⟩

end Trefoil.OneHole.Extraction
