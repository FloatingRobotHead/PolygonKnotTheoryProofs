module

public import KnotRemanence.DescendingLayerIsotopy

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Two versions of one outside arc, with their common height parameter.
They agree outside the open layer in which the arc is being changed. -/
structure DescendingTrackPair where
  heights : Set ℝ
  active : Set ℝ
  x₀ : ℝ → ℝ
  x₁ : ℝ → ℝ
  y₀ : ℝ → ℝ
  y₁ : ℝ → ℝ
  continuous_x₀ : Continuous x₀
  continuous_x₁ : Continuous x₁
  continuous_y₀ : Continuous y₀
  continuous_y₁ : Continuous y₁
  nonneg_x₀ : ∀ z, 0 ≤ x₀ z
  positive_active : ∀ z ∈ active, 0 < x₀ z ∧ 0 < x₁ z
  same_outside : ∀ z ∉ active, x₀ z = x₁ z ∧ y₀ z = y₁ z

def DescendingTrackPair.source (T : DescendingTrackPair) (z : ℝ) : PullSpace :=
  pullPoint (T.x₀ z) (T.y₀ z) z

def DescendingTrackPair.target (T : DescendingTrackPair) (z : ℝ) : PullSpace :=
  pullPoint (T.x₁ z) (T.y₁ z) z

theorem DescendingTrackPair.isotopy (T : DescendingTrackPair) :
    ∃ H : AmbientIsotopy PullSpace,
      (∀ z, H.homeomorph 1 (T.source z) = T.target z) ∧
      ∀ t p, p 0 ≤ 0 ∨ p 2 ∉ T.active → H.homeomorph t p = p := by
  obtain ⟨H,htrack,hleft,houtside⟩ := layerIsotopy_track
    T.x₀ T.x₁ T.y₀ T.y₁ T.continuous_x₀ T.continuous_x₁ T.continuous_y₀ T.continuous_y₁
    (fun z => by
      by_cases hz : z ∈ T.active
      · exact Or.inl (T.positive_active z hz)
      · obtain ⟨hx,hy⟩ := T.same_outside z hz
        exact Or.inr ⟨hx,sub_eq_zero.mpr hy.symm⟩)
  refine ⟨H,htrack,fun t p hp => ?_⟩
  rcases hp with hp | hp
  · exact hleft t p hp (T.nonneg_x₀ _)
  · exact houtside t p (T.same_outside _ hp).1 (T.same_outside _ hp).2

/-- The whole collection of outside arcs can move simultaneously by
composition, with the common planar core fixed. Each layer may abut
another at an endpoint, as long as changes avoid the other arc's heights. -/
theorem descendingTracks_joint_isotopy {A : Type*} [Fintype A]
    (T : A → DescendingTrackPair)
    (hdis : Pairwise (fun i j => Disjoint (T i).active (T j).heights)) :
    ∃ H : AmbientIsotopy PullSpace,
      (∀ t p, p 0 ≤ 0 → H.homeomorph t p = p) ∧
      ∀ j z, z ∈ (T j).heights → H.homeomorph 1 ((T j).source z) = (T j).target z := by
  classical
  choose J hJ hfix using fun j => (T j).isotopy
  have aux (s : Finset A) : ∃ H : AmbientIsotopy PullSpace,
      (∀ t p, p 0 ≤ 0 → H.homeomorph t p = p) ∧
      ∀ j z, z ∈ (T j).heights → H.homeomorph 1 ((T j).source z) =
        if j ∈ s then (T j).target z else (T j).source z := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨AmbientIsotopy.refl PullSpace,fun _ _ _ => rfl,fun j z _ => by simp [AmbientIsotopy.refl]⟩
    | @insert i s hi ih =>
      obtain ⟨H,hH,hHs⟩ := ih
      refine ⟨H.trans (J i),fun t p hp => ?_,fun j z hz => ?_⟩
      · change (J i).homeomorph t (H.homeomorph t p) = p
        rw [hH t p hp]
        exact hfix i t p (Or.inl hp)
      · change (J i).homeomorph 1 (H.homeomorph 1 ((T j).source z)) = _
        rw [hHs j z hz]
        by_cases he : j = i
        · subst j
          simpa [hi] using hJ i z
        · have havoid : z ∉ (T i).active :=
            fun h => Set.disjoint_left.mp (hdis (fun h => he h.symm)) h hz
          have hsource := hfix i 1 ((T j).source z) (Or.inr havoid)
          have htarget := hfix i 1 ((T j).target z) (Or.inr havoid)
          by_cases hj : j ∈ s
          · simpa [hj] using htarget
          · simpa [he,hj] using hsource
  obtain ⟨H,hH,ht⟩ := aux Finset.univ
  exact ⟨H,hH,fun j z hz => by simpa using ht j z hz⟩

/-- Classification for normalized descending forms with an identified
core and the same height-parameterized attachments. This handles arbitrary
finite collections of outside arcs and permits different planar projections. -/
theorem descending_layered_ambientRelated {A X Y : Type*} [Fintype A]
    (T : A → DescendingTrackPair)
    (hdis : Pairwise (fun i j => Disjoint (T i).active (T j).heights))
    (core : X → PullSpace) (hcore : ∀ x, core x 0 ≤ 0)
    (part : Y → X ⊕ (Σ j, (T j).heights)) :
    AmbientRelated
      (fun y => (part y).elim core (fun q => (T q.1).source q.2.1))
      (fun y => (part y).elim core (fun q => (T q.1).target q.2.1)) := by
  obtain ⟨H,hfixed,htrack⟩ := descendingTracks_joint_isotopy T hdis
  refine ⟨H,fun y => ?_⟩
  cases hy : part y with
  | inl x => simpa [hy] using hfixed 1 (core x) (hcore x)
  | inr q => simpa [hy] using htrack q.1 q.2.1 q.2.2

end
end KnotRemanence
