import IntrexagonSpectatorClearance436
import GoodPlaneExtraction

/-!
# The late cone and an earlier original contact

This is the compact-clearance step used before the cuts are chosen. Its order
hypothesis concerns only the physical line stations in the late source arc.
-/

namespace Trefoil.Intrexagon

open Set Metric Filter AlignedCut OneHole.Extraction
open scoped Topology RealInnerProductSpace

/-- The late original arc's cone misses an earlier station if every physical
line hit of that arc has a larger station. Exposure rules out stations at or
behind the anchor. -/
theorem earlier_original_point_misses_late_cone {K : AnalyticKnot}
    {a i j t x : ℝ} (exposed : Exposed K a)
    (aj : a < j) (jt : j ≤ t) (short : t < a+1)
    (station : K.curve i = edge (K.curve a) (K.curve t) x) (x1 : x < 1)
    (later : ∀ s ∈ Icc j t, ∀ z ∈ Ioo (0 : ℝ) 1,
      K.curve s = edge (K.curve a) (K.curve t) z → x < z) :
    K.curve i ∉ sweep (K.curve t) (K.curve '' Icc j t) := by
  obtain ⟨n,_,support⟩ := exposed
  let d := K.curve t-K.curve a
  let H : Space →ₗ[ℝ] ℝ := -(innerSL ℝ n).toLinearMap
  have positive (s) (hs : s ∈ Icc j t) : 0 < H (K.curve s-K.curve a) := by
    have strict := support s (curve_distinct_short K (aj.trans_le hs.1)
      (hs.2.trans_lt short))
    change 0 < -⟪n,K.curve s-K.curve a⟫
    rw [inner_sub_right]
    linarith
  have atTerminal : 0 < H d := positive t (right_mem_Icc.mpr jt)
  let T := (fun Y : Space => Y-K.curve a) '' (K.curve '' Icc j t)
  have supp : ∀ Y ∈ T, 0 < H Y := by
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact positive s hs
  have ordered : ∀ z ∈ Ioo (0 : ℝ) 1, z • d ∈ T → x < z := by
    rintro z hz ⟨_,⟨s,hs,rfl⟩,eq⟩
    change K.curve s-K.curve a = z • d at eq
    apply later s hs z hz
    calc
      K.curve s = K.curve a+(K.curve s-K.curve a) := by abel
      _ = K.curve a+z • d := by rw [eq]
      _ = edge (K.curve a) (K.curve t) z := by dsimp [d,edge]; module
  have avoids := earlier_station_not_mem_late_cone_of_support H atTerminal x1 supp ordered
  have atStation : K.curve i-K.curve a = x • d := by
    rw [station]
    dsimp [edge,d]
    module
  intro hit
  apply avoids
  rw [←atStation]
  exact (sub_mem_sweep_iff (K.curve a) (K.curve t) (K.curve i)
    (K.curve '' Icc j t)).mpr hit

/-- The preceding exclusion has a uniform positive clearance budget. -/
theorem earlier_original_point_has_uniform_clearance {K : AnalyticKnot}
    {a i j t x : ℝ} (exposed : Exposed K a)
    (aj : a < j) (jt : j ≤ t) (short : t < a+1)
    (station : K.curve i = edge (K.curve a) (K.curve t) x) (x1 : x < 1)
    (later : ∀ s ∈ Icc j t, ∀ z ∈ Ioo (0 : ℝ) 1,
      K.curve s = edge (K.curve a) (K.curve t) z → x < z) :
    ∃ ε > 0, ∀ (D : Space) (U J : Set Space), dist D (K.curve t) ≤ ε →
      U ⊆ balls ε (K.curve '' Icc j t) → J ⊆ balls ε {K.curve i} →
      Disjoint (sweep D U) J := by
  exact stable_cone_clearance
    (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous)
    isClosed_singleton (Set.disjoint_singleton_right.mpr
      (earlier_original_point_misses_late_cone exposed aj jt short station x1 later))

/-- A small movement of either endpoint of a compact source interval changes
its curve image by a small amount. This needs only continuity at the endpoints. -/
theorem interval_image_subset_balls {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b ε : ℝ} (ab : a ≤ b)
    (ca : ContinuousAt f a) (cb : ContinuousAt f b) (ep : 0 < ε) :
    ∃ δ > 0, ∀ l r : ℝ, |l-a| < δ → |r-b| < δ →
      f '' Icc l r ⊆ AlignedCut.balls ε (f '' Icc a b) := by
  obtain ⟨d,dp,nearA⟩ := Metric.continuousAt_iff.mp ca ε ep
  obtain ⟨e,epos,nearB⟩ := Metric.continuousAt_iff.mp cb ε ep
  refine ⟨min d e,lt_min dp epos,?_⟩
  intro l r hl hr y hy
  obtain ⟨u,hu,rfl⟩ := hy
  by_cases ua : u < a
  · refine ⟨f a,mem_image_of_mem _ (left_mem_Icc.mpr ab),?_⟩
    apply le_of_lt (nearA ?_)
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ua)]
    have lower := (abs_lt.mp hl).1
    have md := min_le_left d e
    linarith [hu.1]
  by_cases ub : b < u
  · refine ⟨f b,mem_image_of_mem _ (right_mem_Icc.mpr ab),?_⟩
    apply le_of_lt (nearB ?_)
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ub)]
    have upper := (abs_lt.mp hr).2
    have me := min_le_right d e
    linarith [hu.2]
  · exact ⟨f u,mem_image_of_mem _ ⟨le_of_not_gt ua,le_of_not_gt ub⟩,
      by simpa using ep.le⟩

end Trefoil.Intrexagon
