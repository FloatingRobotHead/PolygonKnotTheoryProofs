import SpherePole
import KnotRemanence.DescendingAlignedShadows
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology
noncomputable section

private def stationary (m : PullSpace) : DescendingTrackPair where
  heights := {m 2}
  active := ∅
  x₀ := fun _ => max 0 (m 0)
  x₁ := fun _ => max 0 (m 0)
  y₀ := fun _ => m 1
  y₁ := fun _ => m 1
  continuous_x₀ := continuous_const
  continuous_x₁ := continuous_const
  continuous_y₀ := continuous_const
  continuous_y₁ := continuous_const
  nonneg_x₀ _ := le_max_left _ _
  positive_active _ h := h.elim
  same_outside _ _ := ⟨rfl,rfl⟩

/-- During simultaneous comparison of separated exterior arcs, an extra point
at a height outside all open moving layers can be fixed at the endpoint. -/
theorem joint_with_point {A : Type*} [Fintype A] (T : A → DescendingTrackPair)
    (dis : Pairwise (fun i j => Disjoint (T i).active (T j).heights))
    (m : PullSpace) (clear : ∀ j, m 2 ∉ (T j).active) :
    ∃ H : AmbientIsotopy PullSpace, H.homeomorph 1 m = m ∧
      (∀ t p, p 0 ≤ 0 → H.homeomorph t p = p) ∧
      ∀ j z, z ∈ (T j).heights → H.homeomorph 1 ((T j).source z) = (T j).target z := by
  let U : Option A → DescendingTrackPair := Option.elim' (stationary m) T
  have dd : Pairwise (fun i j => Disjoint (U i).active (U j).heights) := by
    intro i j ne
    cases i with
    | none => exact Set.disjoint_left.mpr (fun _ h _ => h.elim)
    | some i =>
      cases j with
      | none =>
        apply Set.disjoint_left.mpr
        intro z hz h
        exact clear i (Set.mem_singleton_iff.mp h ▸ hz)
      | some j => exact dis (fun e => ne (congrArg some e))
  obtain ⟨H,core,track⟩ := descendingTracks_joint_isotopy U dd
  refine ⟨H,?_,core,fun j => track (some j)⟩
  by_cases hx : m 0 ≤ 0
  · exact core _ _ hx
  · have here := track none (m 2) (Set.mem_singleton _)
    have val : pullPoint (max 0 (m 0)) (m 1) (m 2) = m := by
      rw [max_eq_right (le_of_not_ge hx)]
      exact pullPoint_of_pullProjection m
    change H.homeomorph 1 (pullPoint (max 0 (m 0)) (m 1) (m 2)) = pullPoint (max 0 (m 0)) (m 1) (m 2) at here
    simpa only [val] using here

/-- A half-plane comparison can be chosen to fix an arbitrary additional
point at a height unused by the moving pieces. -/
theorem aligned_with_point {A : Type*} [Fintype A] {L : DescendingOutsideIntervals A}
    {p q : ℝ → ProjectionPlane} (H : AlignedDescendingShadows L p q)
    (hp : Continuous p) (hq : Continuous q) (h : ℝ → ℝ) (hh : ∀ t ∈ L.outside, h t = -t)
    (m : PullSpace) (clear : ∀ j, m 2 ∉ Ioo (-L.right j) (-L.left j)) :
    ∃ F : AmbientIsotopy PullSpace, F.homeomorph 1 m = m ∧
      ∀ t, F.homeomorph 1 (pullPoint (p t).1 (p t).2 (h t)) = pullPoint (q t).1 (q t).2 (h t) := by
  let T := H.tracks hp hq
  have hdis : Pairwise (fun i j => Disjoint (T i).active (T j).heights) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hz ht
    change -L.right i < z ∧ z < -L.left i at hz
    change -L.right j ≤ z ∧ z ≤ -L.left j at ht
    exact Set.disjoint_left.mp (L.separated ne)
      (show -z ∈ Icc (L.left i) (L.right i) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
      (show -z ∈ Icc (L.left j) (L.right j) from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  obtain ⟨F,fixed,core,track⟩ := joint_with_point T hdis m clear
  refine ⟨F,fixed,fun t => ?_⟩
  by_cases ht : t ∈ L.outside
  · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    have hz : -t ∈ (T j).heights := by
      exact ⟨by change -L.right j ≤ -t;linarith [hj.2],by change -t ≤ -L.left j;linarith [hj.1]⟩
    simpa only [hh t ht, T, AlignedDescendingShadows.tracks, DescendingTrackPair.source,
      DescendingTrackPair.target,L.paramAt_neg j hj] using track j (-t) hz
  · have ha : ∀ j, t ∉ Ioo (L.left j) (L.right j) :=
      fun j hj => ht (mem_iUnion.mpr ⟨j,Ioo_subset_Icc_self hj⟩)
    obtain ⟨he,left⟩ := H.core_eq t ha
    simpa only [← he] using core 1 (pullPoint (p t).1 (p t).2 (h t)) left

#print axioms aligned_with_point
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
