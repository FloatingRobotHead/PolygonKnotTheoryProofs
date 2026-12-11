import TrexagonCompat
import PhysicalSpectatorTangles

namespace Trefoil.SpectatorEdit
open Set Metric Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

structure BallModel where
  center : Space
  radius : ℝ
  positive : 0 < radius
  before : Bool × Time → Space
  after : Bool × Time → Space
  beforeEmb : IsEmbedding before
  afterEmb : IsEmbedding after
  ends : ∀ e (u : Time), u=0 ∨ u=1 → after (e,u) = before (e,u)
  boundary : ∀ e (u : Time), u=0 ∨ u=1 → before (e,u) ∈ sphere center radius
  interior : ∀ e (u : Time), u≠0 → u≠1 →
    before (e,u) ∈ ball center radius ∧ after (e,u) ∈ ball center radius

private theorem within (D : BallModel) (v : Bool × Time) :
    D.before v ∈ closedBall D.center D.radius ∧ D.after v ∈ closedBall D.center D.radius := by
  obtain ⟨e,u⟩ := v
  by_cases h : u=0 ∨ u=1
  · rw [D.ends e u h]
    exact ⟨sphere_subset_closedBall (D.boundary e u h),sphere_subset_closedBall (D.boundary e u h)⟩
  · push_neg at h
    obtain ⟨a,b⟩ := D.interior e u h.1 h.2
    exact ⟨ball_subset_closedBall a,ball_subset_closedBall b⟩

private theorem join_embedded (D : ι → BallModel)
    (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
      (closedBall (D k).center (D k).radius)))
    (f : ι → Bool × Time → Space) (emb : ∀ j, IsEmbedding (f j))
    (inside : ∀ j v, f j v ∈ closedBall (D j).center (D j).radius) :
    IsEmbedding (fun d : ι × Bool × Time => f d.1 d.2) := by
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · exact continuous_prod_of_discrete_left.mpr (fun j => (emb j).continuous)
  · rintro ⟨j,u⟩ ⟨k,v⟩ eq
    change f j u = f k v at eq
    have same : j=k := by
      by_contra ne
      exact disjoint_left.mp (apart ne) (inside j u) (eq.symm ▸ inside k v)
    subst k
    exact congrArg (Prod.mk j) ((emb j).injective eq)

def of_ball_models (D : ι → BallModel)
    (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
      (closedBall (D k).center (D k).radius))) : Edits ι where
  center j := (D j).center
  radius j := (D j).radius
  positive j := (D j).positive
  apart := apart
  old d := (D d.1).before d.2
  newPath d := (D d.1).after d.2
  oldEmb := join_embedded D apart _ (fun j => (D j).beforeEmb) (fun j v => (within (D j) v).1)
  newEmb := join_embedded D apart _ (fun j => (D j).afterEmb) (fun j v => (within (D j) v).2)
  endpoints j := (D j).ends
  boundary j := (D j).boundary
  interior j := (D j).interior

end
end Trefoil.SpectatorEdit
