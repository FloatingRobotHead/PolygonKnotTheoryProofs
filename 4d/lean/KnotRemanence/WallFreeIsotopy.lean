module

public import KnotRemanence.EmbeddingIsotopy
public import KnotRemanence.GenericPolygons
public import KnotRemanence.SourceMotion

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Every continuous wall-free source-parameter path yields a genuine isotopy
through embeddings of the glued polygon domain. -/
theorem wallFree_embeddingIsotopy {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (hn : 4 ≤ n)
    (γ : ℝ → Fin 3 → ℝ) (hγ : Continuous γ) {u v : Fin n → ℝ} (p : Path u v)
    (hw : ∀ t, p t ∉ coplanarityWalls γ n) :
    Nonempty (EmbeddingIsotopy
      (P.withPoints (fun i => γ (u i))).realization
      (P.withPoints (fun i => γ (v i))).realization) := by
  have hp (i : Fin n) : Continuous (fun t => γ (p t i)) :=
    hγ.comp ((continuous_apply i).comp p.continuous)
  have h := P.general_position_embeddingIsotopy (fun t i => γ (p t i)) hp
    (fun t => vertexGeneralPosition_of_off_walls γ (p t) hn (hw t))
  have h0 : (fun i => γ (p 0 i)) = (fun i => γ (u i)) := by
    funext i
    exact congrArg γ (congrFun p.source i)
  have h1 : (fun i => γ (p 1 i)) = (fun i => γ (v i)) := by
    funext i
    exact congrArg γ (congrFun p.target i)
  rw [h0,h1] at h
  exact h

/-- A certified generic path has closed embedded polygon slices away from its
finite wall-event set. -/
theorem SourceMotion.embedded_off_wall_times {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (hn : 4 ≤ n)
    {γ : ℝ → Fin 3 → ℝ} {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ}
    (p : SourceMotion γ D u v) (t : unitInterval) (ht : t ∉ pathWallTimes γ p.path) :
    IsClosedEmbedding (P.withPoints (fun i => γ (p.path t i))).realization :=
  (P.withPoints _).general_position_isClosedEmbedding
    (vertexGeneralPosition_of_off_walls γ (p.path t) hn ht)

/-- The exceptional times for embedded polygon slices are contained in an
explicitly proved finite set. No knot interpretation of a wall is assumed. -/
theorem SourceMotion.finitely_many_possible_singular_slices {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (hn : 4 ≤ n)
    {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ} (p : SourceMotion γ D u v) :
    {t : unitInterval | ¬ IsClosedEmbedding
      (P.withPoints (fun i => γ (p.path t i))).realization}.Finite := by
  apply (p.finite_wall_times hγ).subset
  intro t ht
  by_contra hw
  exact ht (p.embedded_off_wall_times P hn t hw)

end
end KnotRemanence
