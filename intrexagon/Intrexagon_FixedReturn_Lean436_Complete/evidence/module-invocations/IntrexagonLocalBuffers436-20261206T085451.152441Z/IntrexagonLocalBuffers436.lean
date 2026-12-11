import IntrexagonSingleCrossing436
import CentralCornerTraces
import FocusCasesEditedClosures
import Trefoil.BufferedPhysicalSmoothing

/-! Geometry of the compact corner buffers in the single edited crossing. -/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle EndpointBall
open scoped Topology
open private independent_three shift_pair from GoodPlaneExtraction
open private third_point_off_secant from TransferGeometry
open private original_reversed_cut from IntrexagonSingleCrossing436
noncomputable section

theorem OriginalArcCut.corner_frame
    {K : AnalyticKnot} {a l r b w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (hw : w∈Ioo (0:ℝ) 1)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    LinearIndependent ℝ ![deriv K.curve b,K.curve b-P,K.curve r-P] := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
  have onP : G.normal P=G.level := by simp [pa,edge,ga,gb]; ring
  have base := G.noThree b a r gb ga gr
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

/-- Goodness rules out a tangency to the boundary of the corner. Thus even a
closed-segment contact with the closed opposite triangle gives a trefoil. -/
theorem closed_corner_collision_supplies_hexagon
    {K : AnalyticKnot} {a l r b s t v w α β γ : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hs : s∈Icc a l) (ht : t∈Icc (0:ℝ) 1)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (ap : 0≤α) (bp : 0≤β) (gp : 0≤γ) (total : α+β+γ=1)
    (hit : edge (K.curve a) (K.curve s) t=α • P+β • K.curve b+γ • K.curve r) :
    HasTrefoilHexagon K := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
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
    exact third_point_off_secant G ga gb
      (curve_distinct_short K (by linarith) short) ea eb _
      (cancel_secant_parameter tp hline))
  have abpos : 0<α+β := lt_of_le_of_ne (add_nonneg ap bp) (by
    intro eq
    have az : α=0 := by linarith
    have bz : β=0 := by linarith
    have go : γ=1 := by linarith
    have hline : edge (K.curve a) (K.curve s) t =
        edge (K.curve a) (K.curve r) 1 := by simpa [az,bz,go,edge] using hit
    exact third_point_off_secant G ga gr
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
    exact third_point_off_secant G gl gr
      (curve_distinct_short K lr (by linarith)) el er _ epoint
  apply corner_incidence_supplies_hexagon cut si hv hw pl pa
  exact Intrexagon.NewConeAlgebra.strict_incidence_of_closed_corner hw ⟨tp,ht.2⟩
    pa ap bp gpos abpos total insideTime hit

/-- No intrexagon implies the entire early original cone misses the closed
late triangle, including its boundary. -/
theorem OriginalArcCut.early_cone_misses_late_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
      (triangleDisk P (K.curve b) (K.curve r)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht,E,⟨s,hs,rfl⟩,eq⟩ ⟨⟨i,j⟩,point⟩
  apply noHex
  apply closed_corner_collision_supplies_hexagon cut hs ht hv hw pl pa
    (mul_nonneg (sub_nonneg.mpr j.property.2) (sub_nonneg.mpr i.property.2))
    (mul_nonneg (sub_nonneg.mpr j.property.2) i.property.1) j.property.1
    (show (1-(j:ℝ))*(1-(i:ℝ))+(1-(j:ℝ))*(i:ℝ)+(j:ℝ)=1 by ring)
  calc
    edge (K.curve a) (K.curve s) t = x := eq.symm
    _ = edge (edge P (K.curve b) i) (K.curve r) j := point.symm
    _ = _ := by unfold edge; module

/-- The source-reversed corner obstruction. -/
theorem OriginalArcCut.late_cone_misses_early_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b))
      (triangleDisk P (K.curve a) (K.curve l)) := by
  have noRev : ¬HasTrefoilHexagon (reverseSource K) := fun h => noHex (trexagon_of_reversed_source h)
  have reverse := (original_reversed_cut cut).early_cone_misses_late_triangle noRev
    (show 1-v∈Ioo (0:ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
    (show 1-w∈Ioo (0:ℝ) 1 by constructor <;> linarith [hw.1,hw.2])
    (by simpa only [reverseSource,neg_neg,revEdge] using pl)
    (by simpa only [reverseSource,neg_neg,revEdge] using pa)
  rw [reverse_original_arc] at reverse
  simpa only [reverseSource,neg_neg] using reverse

end
end Trefoil.OneHole.Extraction
