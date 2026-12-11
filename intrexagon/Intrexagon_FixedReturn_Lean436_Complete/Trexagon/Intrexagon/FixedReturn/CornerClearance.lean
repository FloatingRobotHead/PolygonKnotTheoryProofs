import Intrexagon.FixedReturn.AnchoredCorner
import SmoothedDiskPiercing

/-!
# Corner clearance for retained original pieces

The active chord CD has neither return anchor.  Consequently its additional
intersections must be excluded by the actual singular trace, rather than by
strengthening anchored goodness.  These lemmas expose that condition and
prove the closed-corner clearance from it and the original trefoil obstruction.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private independent_three shift_pair from GoodPlaneExtraction
open private reverse_seg from SixSourceResolutions
noncomputable section

theorem OriginalArcCut.corner_frame
    {K : AnalyticKnot} {a l r b w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (hw : w∈Ioo (0:ℝ) 1)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    LinearIndependent ℝ ![deriv K.curve b,K.curve b-P,K.curve r-P] := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨gl,gr⟩ := cut.hits
  have ga := G.left_hit
  have gb := G.right_hit
  have onP : G.normal P=G.level := by simp [pa,edge,ga,gb]; ring
  have base := G.noThree b a r (Or.inr (Or.inl rfl)) gb ga gr
    (curve_distinct_short K (by linarith) short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have shifted := shift_pair hw.2 base
  rw [←pa] at shifted
  exact independent_three (G.transverse b gb)
    (by rw [map_sub,gb,onP,sub_self]) (by rw [map_sub,gr,onP,sub_self]) shifted

private theorem cancel_secant_parameter {A E B : Space} {t c : ℝ}
    (tp : 0<t) (hit : edge A E t=edge A B c) : E=edge A B (c/t) := by
  have rel : t • (E-A) = c • (B-A) := by
    calc
      _ = edge A E t-A := by unfold edge; module
      _ = edge A B c-A := by rw [hit]
      _ = _ := by unfold edge; module
  calc
    E = A + t⁻¹ • (t • (E-A)) := by
      rw [smul_smul,inv_mul_cancel₀ tp.ne',one_smul]; abel
    _ = A + (c/t) • (B-A) := by rw [rel,smul_smul,div_eq_inv_mul]
    _ = _ := by unfold edge; module

/-- Anchored goodness handles the return-side boundaries.  A contact on
the active CD side is excluded using the actual singular trace's additional
intersection condition, not a forbidden unanchored collinear triple. -/
theorem closed_corner_collision_supplies_hexagon
    {K : AnalyticKnot} {a l r b s t v w α β γ : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hs : s∈Icc a l)
    (active_clear : s∈Ioo a l → K.curve s∉seg (K.curve l) (K.curve r))
    (ht : t∈Icc (0:ℝ) 1)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (ap : 0≤α) (bp : 0≤β) (gp : 0≤γ) (total : α+β+γ=1)
    (hit : edge (K.curve a) (K.curve s) t=α • P+β • K.curve b+γ • K.curve r) :
    HasTrefoilHexagon K := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨gl,gr⟩ := cut.hits
  have ga := G.left_hit
  have gb := G.right_hit
  obtain ⟨H,hB,hR,hA,hL⟩ := sector_separator (K.curve a) (K.curve l) (K.curve r)
    (K.curve b) P (deriv K.curve b) (cut.corner_frame hw pa) hv hw pl pa
  have affineH (X Y : Space) (z : ℝ) :
      H (edge X Y z-P)=(1-z)*H (X-P)+z*H (Y-P) := by
    rw [show edge X Y z-P=(1-z) • (X-P)+z • (Y-P) by unfold edge; module]
    simp
  have value : (1-t)*H (K.curve a-P)+t*H (K.curve s-P)=β+γ := by
    have repr : edge (K.curve a) (K.curve s) t-P =
        β • (K.curve b-P)+γ • (K.curve r-P) := by
      rw [hit,show α=1-β-γ by linarith]; module
    have eq := congrArg H repr
    simpa [affineH,map_add,map_smul,hB,hR] using eq
  have tp : 0<t := lt_of_le_of_ne ht.1 (by
    intro eq
    have zero : t=0 := eq.symm
    rw [zero] at value
    simp only [sub_zero,one_mul,zero_mul,add_zero] at value
    linarith)
  have si : s∈Ioo a l := by
    constructor
    · apply lt_of_le_of_ne hs.1
      intro eq
      have same : s=a := eq.symm
      rw [same] at value
      nlinarith
    · apply lt_of_le_of_ne hs.2
      intro eq
      rw [eq] at value
      have neg : (1-t)*H (K.curve a-P)+t*H (K.curve l-P)<0 :=
        (convex_Iio (0:ℝ)) hA hL (sub_nonneg.mpr ht.2) ht.1 (by ring)
      linarith
  have ea : K.curve s≠K.curve a := curve_distinct_short K si.1 (by linarith [si.2])
  have eb : K.curve s≠K.curve b := (curve_distinct_short K (by linarith [si.2])
    (by linarith [si.1])).symm
  have er : K.curve s≠K.curve r := (curve_distinct_short K (by linarith [si.2])
    (by linarith [si.1])).symm
  have el : K.curve s≠K.curve l := (curve_distinct_short K si.2
    (by linarith [si.1])).symm
  have gpos : 0<γ := lt_of_le_of_ne gp (by
    intro gz
    have gz : γ=0 := gz.symm
    have hline : edge (K.curve a) (K.curve s) t =
        edge (K.curve a) (K.curve b) (α*w+β) := by
      rw [hit,gz,zero_smul,add_zero,pa,show β=1-α by linarith]
      unfold edge; module
    exact G.third_point_off_secant (by tauto) ga gb
      (curve_distinct_short K (by linarith) short) ea eb _
      (cancel_secant_parameter tp hline))
  have abpos : 0<α+β := lt_of_le_of_ne (add_nonneg ap bp) (by
    intro eq
    have az : α=0 := by linarith
    have bz : β=0 := by linarith
    have go : γ=1 := by linarith
    have hline : edge (K.curve a) (K.curve s) t =
        edge (K.curve a) (K.curve r) 1 := by simpa [az,bz,go,edge] using hit
    exact G.third_point_off_secant (by tauto) ga gr
      (curve_distinct_short K (al.trans lr) (by linarith)) ea er _
      (cancel_secant_parameter tp hline))
  have insideTime : β=0 → t<1 := by
    intro bz
    apply lt_of_le_of_ne ht.2
    intro tone
    have epoint : K.curve s=edge (K.curve l) (K.curve r) (α*v+γ) := by
      have e := hit
      rw [tone,edge] at e
      simp only [sub_self,zero_smul,one_smul,zero_add] at e
      rw [e,bz,zero_smul,add_zero,pl,show γ=1-α by linarith]
      unfold edge; module
    apply active_clear si
    have weights : α*v+γ∈Icc (0:ℝ) 1 := by
      constructor
      · exact add_nonneg (mul_nonneg ap hv.1.le) gp
      · nlinarith [mul_nonneg ap (sub_nonneg.mpr hv.2.le)]
    exact ⟨⟨α*v+γ,weights⟩,epoint.symm⟩
  apply corner_incidence_supplies_hexagon cut si hv hw pl pa
  exact Intrexagon.NewConeAlgebra.strict_incidence_of_closed_corner hw ⟨tp,ht.2⟩
    pa ap bp gpos abpos total insideTime hit


/-- The cone over retained original pieces misses the full late corner.
Only the allowed attachment at C may meet the active chord CD. -/
theorem retained_cone_misses_late_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    {R : Set Space} (retained : R ⊆ originalArc K a l)
    (active_clear : R ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve l})
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint (AlignedCut.sweep (K.curve a) R)
      (triangleDisk P (K.curve b) (K.curve r)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht,Y,hY,eq⟩ ⟨⟨i,j⟩,point⟩
  obtain ⟨s,hs,rfl⟩ := retained hY
  have active_at : s∈Ioo a l → K.curve s∉seg (K.curve l) (K.curve r) := by
    intro strict on_active
    have same : K.curve s = K.curve l := active_clear ⟨hY, on_active⟩
    exact (curve_distinct_short K strict.2
      (by linarith [cut.order.2.2.2, strict.1, cut.order.2.1, cut.order.2.2.1])).symm same
  apply noHex
  apply closed_corner_collision_supplies_hexagon cut hs active_at ht hv hw pl pa
    (mul_nonneg (sub_nonneg.mpr j.property.2) (sub_nonneg.mpr i.property.2))
    (mul_nonneg (sub_nonneg.mpr j.property.2) i.property.1) j.property.1
    (show (1-(j:ℝ))*(1-(i:ℝ))+(1-(j:ℝ))*(i:ℝ)+(j:ℝ)=1 by ring)
  calc
    edge (K.curve a) (K.curve s) t = x := eq.symm
    _ = edge (edge P (K.curve b) i) (K.curve r) j := point.symm
    _ = _ := by unfold edge; module

/-- In particular the retained pieces themselves miss the late corner. -/
theorem retained_originals_miss_late_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    {R : Set Space} (retained : R ⊆ originalArc K a l)
    (active_clear : R ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve l})
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint R (triangleDisk P (K.curve b) (K.curve r)) := by
  apply (retained_cone_misses_late_triangle cut noHex retained active_clear hv hw pl pa).mono_left
  intro Y hY
  exact ⟨1, by norm_num, Y, hY, by simp [edge]⟩

/-- Source reversal gives late-cone clearance of the early triangle.  The
untouched late original arc meets the active chord only at D. -/
theorem late_cone_misses_early_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (active_clear : originalArc K r b ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve r})
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b))
      (triangleDisk P (K.curve a) (K.curve l)) := by
  have noRev : ¬HasTrefoilHexagon (EndpointBall.reverseSource K) :=
    fun h => noHex (trexagon_of_reversed_source h)
  have reverse_clear : originalArc (EndpointBall.reverseSource K) (-b) (-r) ∩
      seg ((EndpointBall.reverseSource K).curve (-r))
        ((EndpointBall.reverseSource K).curve (-l)) ⊆
      {((EndpointBall.reverseSource K).curve (-r))} := by
    intro Y hY
    rw [reverse_originalArc] at hY
    have active : Y ∈ seg (K.curve l) (K.curve r) := by
      have raw := hY.2
      simp only [EndpointBall.reverseSource, neg_neg] at raw
      rw [reverse_seg] at raw
      exact raw
    simpa only [EndpointBall.reverseSource, neg_neg] using active_clear ⟨hY.1, active⟩
  have reversed := retained_cone_misses_late_triangle cut.reverse noRev
    (Subset.refl _) reverse_clear
    (show 1-v∈Ioo (0:ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
    (show 1-w∈Ioo (0:ℝ) 1 by constructor <;> linarith [hw.1,hw.2])
    (by simpa only [EndpointBall.reverseSource,neg_neg,EndpointBall.revEdge] using pl)
    (by simpa only [EndpointBall.reverseSource,neg_neg,EndpointBall.revEdge] using pa)
  rw [reverse_originalArc] at reversed
  simpa only [EndpointBall.reverseSource,neg_neg] using reversed

end
end Trefoil.FixedReturn
