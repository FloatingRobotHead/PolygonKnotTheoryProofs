import OutsideMarkedPoint
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology
noncomputable section
variable {A : Type*} {L : DescendingOutsideIntervals A} {p q : ℝ → ProjectionPlane}

/-- Portions of connector arcs that already match can cross the boundary
arbitrarily. Only points that actually differ must lie on the moving side. -/
structure CollaredHalfPlane (L : DescendingOutsideIntervals A) (p q : ℝ → ProjectionPlane) : Prop where
  core : ∀ t, (∀ j, t ∉ Ioo (L.left j) (L.right j)) → p t = q t ∧ (p t).1 ≤ 0
  moves : ∀ j t, t ∈ Ioo (L.left j) (L.right j) → p t = q t ∨ 0 < (p t).1 ∧ 0 < (q t).1

private def tracks (H : CollaredHalfPlane L p q) (hp : Continuous p) (hq : Continuous q)
    (j : A) : DescendingTrackPair where
  heights := Icc (-L.right j) (-L.left j)
  active := Ioo (-L.right j) (-L.left j) ∩ {z | p (L.paramAt j z) ≠ q (L.paramAt j z)}
  x₀ z := max 0 (p (L.paramAt j z)).1
  x₁ z := max 0 (q (L.paramAt j z)).1
  y₀ z := (p (L.paramAt j z)).2
  y₁ z := (q (L.paramAt j z)).2
  continuous_x₀ := continuous_const.max (hp.comp (L.paramAt_continuous j)).fst
  continuous_x₁ := continuous_const.max (hq.comp (L.paramAt_continuous j)).fst
  continuous_y₀ := (hp.comp (L.paramAt_continuous j)).snd
  continuous_y₁ := (hq.comp (L.paramAt_continuous j)).snd
  nonneg_x₀ _ := le_max_left _ _
  positive_active z hz := by
    obtain ⟨a,b⟩ := (H.moves _ _ (L.paramAt_interior _ hz.1)).resolve_left hz.2
    exact ⟨a.trans_le (le_max_right _ _), b.trans_le (le_max_right _ _)⟩
  same_outside z hz := by
    have eq : p (L.paramAt j z) = q (L.paramAt j z) := by
      by_cases v : z ∈ Ioo (-L.right j) (-L.left j)
      · exact Classical.byContradiction (fun n => hz ⟨v,n⟩)
      · exact (H.core _ (L.boundary_clear j (L.paramAt_boundary j v))).1
    rw [eq]; exact ⟨rfl,rfl⟩

theorem collared_with_point [Fintype A] (H : CollaredHalfPlane L p q)
    (hp : Continuous p) (hq : Continuous q) (h : ℝ → ℝ) (hh : ∀ t ∈ L.outside, h t = -t)
    (m : PullSpace) (clear : ∀ j, m 2 ∉ Ioo (-L.right j) (-L.left j)) :
    ∃ F : AmbientIsotopy PullSpace, F.homeomorph 1 m = m ∧
      ∀ t, F.homeomorph 1 (pullPoint (p t).1 (p t).2 (h t)) = pullPoint (q t).1 (q t).2 (h t) := by
  let T := tracks H hp hq
  have sep : Pairwise (fun i j => Disjoint (T i).active (T j).heights) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hz ht
    have zi : z ∈ Ioo (-L.right i) (-L.left i) := hz.1
    change -L.right j ≤ z ∧ z ≤ -L.left j at ht
    exact Set.disjoint_left.mp (L.separated ne)
      (show -z ∈ Icc (L.left i) (L.right i) from ⟨by linarith [zi.2],by linarith [zi.1]⟩)
      (show -z ∈ Icc (L.left j) (L.right j) from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  obtain ⟨F,pole,core,move⟩ := joint_with_point T sep m (fun j h => clear j h.1)
  refine ⟨F,pole,fun t => ?_⟩
  by_cases interior : ∃ j, t ∈ Ioo (L.left j) (L.right j)
  · obtain ⟨j,hj⟩ := interior
    have ht := Ioo_subset_Icc_self hj
    have hz : -t ∈ (T j).heights := by exact ⟨by change -L.right j ≤ -t;linarith [ht.2],
      by change -t ≤ -L.left j;linarith [ht.1]⟩
    have clock := hh _ (mem_iUnion.mpr ⟨j,ht⟩)
    by_cases hx : (p t).1 < 0
    · have same : p t=q t := (H.moves _ _ hj).resolve_right (fun v => lt_asymm hx v.1)
      rw [←same];exact core 1 _ hx.le
    · have hq' : 0 ≤ (q t).1 := by
        rcases H.moves _ _ hj with eq|both
        · rw [←eq];exact le_of_not_gt hx
        · exact both.2.le
      simpa only [clock,T,tracks,DescendingTrackPair.source,DescendingTrackPair.target,
        L.paramAt_neg j ht,max_eq_right (le_of_not_gt hx),max_eq_right hq'] using move j (-t) hz
  · obtain ⟨eq,hp⟩ := H.core t (fun j m => interior ⟨j,m⟩)
    rw [←eq]; exact core 1 _ hp
#print axioms collared_with_point
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
