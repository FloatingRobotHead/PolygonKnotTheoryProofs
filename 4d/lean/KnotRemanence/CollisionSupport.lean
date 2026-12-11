module

public import KnotRemanence.WallFreeIsotopy
public import KnotRemanence.EventsOutsideBad

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

/-- A collision of nonadjacent polygon edges gives the actual vanishing wall
with the four corresponding endpoint indices. -/
theorem CyclicPolygon.collision_zero_volume {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (γ : ℝ → Fin 3 → ℝ) (u : Fin n → ℝ)
    (hpoint : P.point = fun i => γ (u i)) (i j : Fin n) (z : Fin 3 → ℝ)
    (hi : z ∈ segment ℝ (P.point i) (P.point (P.next i)))
    (hj : z ∈ segment ℝ (P.point j) (P.point (P.next j))) :
    configurationVolume γ ![i,P.next i,j,P.next j] u = 0 := by
  have h := intersecting_edges_zero_volume (P.point ∘ ![i,P.next i,j,P.next j]) z
    (by simpa using hi) (by simpa using hj)
  simpa [configurationVolume,hpoint,Function.comp_def] using h

/-- At a generic wall, every nonadjacent-edge collision uses exactly the marked
four vertices. This localizes possible singularities, without assuming that
coplanarity itself is always an actual crossing. -/
theorem CyclicPolygon.collision_support_eq {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (γ : ℝ → Fin 3 → ℝ) (u : Fin n → ℝ)
    (hpoint : P.point = fun i => γ (u i)) (hu : u ∉ badConfigurations γ n)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (hz : configurationVolume γ q u = 0)
    (i j : Fin n) (hij : i ≠ j) (hni : P.next i ≠ j) (hnj : P.next j ≠ i)
    (z : Fin 3 → ℝ)
    (hi : z ∈ segment ℝ (P.point i) (P.point (P.next i)))
    (hj : z ∈ segment ℝ (P.point j) (P.point (P.next j))) :
    range (![i,P.next i,j,P.next j] : Fin 4 → Fin n) = range q := by
  apply off_bad_unique_geometric_wall γ u hu _ q
    (four_indices_injective i (P.next i) j (P.next j) (P.next_ne i).symm
      hij hnj.symm hni (P.next.injective.ne hij) (P.next_ne j).symm) hq
    (P.collision_zero_volume γ u hpoint i j z hi hj) hz

/-- The generic motions of chunk 3 satisfy this collision localization at each
wall event, directly for their realized polygon vertices. -/
theorem SourceMotion.collision_support_eq {n : ℕ}
    (P : CyclicPolygon (Fin n) (Fin 3 → ℝ)) (hn : 4 ≤ n)
    {γ : ℝ → Fin 3 → ℝ} {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ}
    (p : SourceMotion γ D u v) (t : unitInterval)
    (q : Fin 4 → Fin n) (hq : Function.Injective q)
    (hz : configurationVolume γ q (p.path t) = 0)
    (i j : Fin n) (hij : i ≠ j) (hni : P.next i ≠ j) (hnj : P.next j ≠ i)
    (z : Fin 3 → ℝ)
    (hi : z ∈ segment ℝ (γ (p.path t i)) (γ (p.path t (P.next i))))
    (hj : z ∈ segment ℝ (γ (p.path t j)) (γ (p.path t (P.next j)))) :
    range (![i,P.next i,j,P.next j] : Fin 4 → Fin n) = range q :=
  (P.withPoints (fun i => γ (p.path t i))).collision_support_eq γ (p.path t) rfl
    (p.avoids_bad hn t) q hq hz i j hij hni hnj z hi hj

end
end KnotRemanence
