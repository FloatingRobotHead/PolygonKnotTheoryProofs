module

public import KnotRemanence.SpatialWitness
public import KnotRemanence.PolygonSimplicity

/-! Connect analytic density to the point and edge conditions of actual polygons.
This still does not define a topological knot or an ambient isotopy. -/

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

/-- Independence of all (k+1)-tuples implies independence of all k-tuples
when there is an unused vertex available. -/
theorem independence_of_one_more {k n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Fin n → E) (hk : k < n)
    (h : ∀ q : Fin (k + 1) → Fin n, Function.Injective q → AffineIndependent ℝ (p ∘ q))
    (q : Fin k → Fin n) (hq : Function.Injective q) : AffineIndependent ℝ (p ∘ q) := by
  classical
  have hn : ¬ Function.Surjective q := by
    intro hs
    have hc := Fintype.card_le_of_surjective q hs
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨c, hc⟩ := not_forall.mp hn
  have hi := h (Fin.snoc q c) (Fin.snoc_injective_of_injective hq hc)
  simpa only [Function.comp_def, Fin.coe_castSuccEmb, Fin.snoc_castSucc] using
    hi.comp_embedding (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))

theorem quadrupleGeneralPosition_vertexGeneralPosition {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (p : Fin n → E) (hn : 4 ≤ n)
    (hp : QuadrupleGeneralPosition p) : VertexGeneralPosition p := by
  have ht := independence_of_one_more p (show 3 < n by omega) hp
  have hpair := independence_of_one_more p (show 2 < n by omega) ht
  refine ⟨?_, ht, hp⟩
  intro i j hij
  by_contra hne
  have hq : Function.Injective (![i, j] : Fin 2 → Fin n) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hi := (hpair _ hq).injective
  have he : (0 : Fin 2) = 1 := hi (by simpa using hij)
  exact Fin.zero_ne_one he

/-- Every wall-free configuration of at least four vertices satisfies the full
general-position input used by the polygon/deletion modules. -/
theorem vertexGeneralPosition_of_off_walls {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (u : Fin n → ℝ) (hn : 4 ≤ n) (hu : u ∉ coplanarityWalls γ n) :
    VertexGeneralPosition (fun i => γ (u i)) := by
  apply quadrupleGeneralPosition_vertexGeneralPosition _ hn
  intro q hq
  apply nonzero_volume_affineIndependent
  exact fun hz => hu ⟨q, hq, hz⟩

theorem nonplanar_exists_vertexGeneralPosition {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (hsize : 4 ≤ n) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, VertexGeneralPosition (fun i => γ (u i)) := by
  obtain ⟨u, hu, hg⟩ := nonplanar_exists_generic_configuration γ hγ hn U hU hne
  exact ⟨u, hu, quadrupleGeneralPosition_vertexGeneralPosition _ hsize hg⟩

/-- Actual polygons with wall-free source parameters satisfy the previously
proved edge-intersection certificate. -/
theorem CyclicPolygon.simple_edges_of_off_walls {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (γ : ℝ → Fin 3 → ℝ) (u : Fin n → ℝ)
    (hpoint : P.point = fun i => γ (u i)) (hn : 4 ≤ n)
    (hu : u ∉ coplanarityWalls γ n) : P.HasSimpleEdges := by
  apply P.simple_edges_of_general_position
  rw [hpoint]
  exact vertexGeneralPosition_of_off_walls γ u hn hu

end
end KnotRemanence
