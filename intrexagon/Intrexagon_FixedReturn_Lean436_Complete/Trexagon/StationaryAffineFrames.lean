import TrexagonCompat
import KnotAffineTransport
import StationaryAlignedInterior
import StationaryAlignedSplitting

namespace Trefoil
open Set Filter Metric
open scoped Topology
noncomputable section

namespace PhysicalWall

theorem source_affineKnot (K : AnalyticKnot) (E : Space ≃ᵃ[ℝ] Space)
    (a t u : ℝ) :
    source (affineKnot K E) a t u = E.linear (source K a t u) := by
  change E (K.curve ((1-u)*t+u*a))-E (K.curve t) =
    E.linear (K.curve ((1-u)*t+u*a)-K.curve t)
  rw [affine_formula E (K.curve ((1-u)*t+u*a)),affine_formula E (K.curve t),map_sub]
  abel

theorem axis_affineKnot (K : AnalyticKnot) (E : Space ≃ᵃ[ℝ] Space)
    (a t : ℝ) : axis (affineKnot K E) a t = E.linear (axis K a t) := by
  change E (K.curve a)-E (K.curve t) = E.linear (K.curve a-K.curve t)
  rw [affine_formula E (K.curve a),affine_formula E (K.curve t),map_sub]
  abel

theorem aligned_affineKnot_iff (K : AnalyticKnot) (E : Space ≃ᵃ[ℝ] Space)
    (a t : ℝ) :
    Aligned (source (affineKnot K E) a t) (axis (affineKnot K E) a t) ↔
      Aligned (source K a t) (axis K a t) := by
  constructor
  · intro h u hu v hv x hx y hy hitU hitV xy
    apply h u hu v hv x hx y hy _ _ xy
    · rw [source_affineKnot,axis_affineKnot,hitU,map_smul]
    · rw [source_affineKnot,axis_affineKnot,hitV,map_smul]
  · intro h u hu v hv x hx y hy hitU hitV xy
    apply h u hu v hv x hx y hy _ _ xy
    · apply E.linear.injective
      simpa only [source_affineKnot,axis_affineKnot,map_smul] using! hitU
    · apply E.linear.injective
      simpa only [source_affineKnot,axis_affineKnot,map_smul] using! hitV

end PhysicalWall

namespace Cone
open PhysicalWall OneHole OneHole.Extraction

namespace StationaryEndpointGeometry

theorem aligned_original {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t : ℝ}
    (D : StationaryEndpointGeometry (affineKnot K F) a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    Aligned (source K a t) (axis K a t) :=
  (aligned_affineKnot_iff K F a t).mp
    (D.aligned ha ht (fun h => noHexagon ((hasTrefoilHexagon_affine_iff K F).mp h)))

theorem protected_spectators_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t u p : ℝ}
    (D : StationaryEndpointGeometry (affineKnot K F) a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    ∃ eps>0, ∀ c : Space, ‖c‖ ≤ eps →
      Disjoint (sweep c (cthickening eps
        (leftLoop (source K a t) (axis K a t) u p)))
        (cthickening eps (sites K a t (Ioc p 1))) ∧
      Disjoint (sweep c (cthickening eps (sites K a t (Ico 0 p))))
        (cthickening eps (rightLoop (source K a t) (axis K a t) u p)) :=
  PhysicalWall.protected_spectators K ha ht exposed
    (D.aligned_original ha ht noHexagon) hu hp hit

theorem nearby_private_protection_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t u p : ℝ}
    (D : StationaryEndpointGeometry (affineKnot K F) a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    let s := (1-u)*t+u*a
    ∃ eps>0, ∀ᶠ z : (ℝ×ℝ)×(ℝ×ℝ) in 𝓝 ((s,t),(a,s)),
      let c := K.curve z.1.2-K.curve t
      let B := cthickening eps (sites K a t (Ico 0 p))
      let C := cthickening eps (sites K a t (Ioc p 1))
      Disjoint (sweep c B) (privateArc K t z.2 ∪ C) ∧
      Disjoint (sweep c (privateArc K t z.1)) C :=
  PhysicalWall.nearby_private_protection K ha ht exposed
    (D.aligned_original ha ht noHexagon) hu hp hit

theorem fixed_event_protected_splittings_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t i : ℝ}
    (D : StationaryEndpointGeometry (affineKnot K F) a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHexagon : ¬HasTrefoilHexagon K)
    (site : i ∈ physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∃ p ∈ Ioo (0:ℝ) 1, K.curve i-K.curve t = p • axis K a t ∧
      ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
        dist (eventMarks E i) ((a,i),(i,t)) < ρ ∧
        ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z :=
  PhysicalWall.fixed_event_protected_splittings_of_aligned ha ht exposed knotted noHexagon
    (D.aligned_original ha ht noHexagon) site windows

end StationaryEndpointGeometry

namespace StationaryInteriorGeometry

theorem aligned_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : StationaryInteriorGeometry (affineKnot K F) a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    Aligned (source K a t) (axis K a t) :=
  (aligned_affineKnot_iff K F a t).mp
    (D.aligned ha ht (fun h => noHexagon ((hasTrefoilHexagon_affine_iff K F).mp h)))

theorem protected_spectators_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c u p : ℝ}
    (D : StationaryInteriorGeometry (affineKnot K F) a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    ∃ eps>0, ∀ center : Space, ‖center‖ ≤ eps →
      Disjoint (sweep center (cthickening eps
        (leftLoop (source K a t) (axis K a t) u p)))
        (cthickening eps (sites K a t (Ioc p 1))) ∧
      Disjoint (sweep center (cthickening eps (sites K a t (Ico 0 p))))
        (cthickening eps (rightLoop (source K a t) (axis K a t) u p)) :=
  PhysicalWall.protected_spectators K ha ht exposed
    (D.aligned_original ha ht noHexagon) hu hp hit

theorem nearby_private_protection_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c u p : ℝ}
    (D : StationaryInteriorGeometry (affineKnot K F) a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    let s := (1-u)*t+u*a
    ∃ eps>0, ∀ᶠ z : (ℝ×ℝ)×(ℝ×ℝ) in 𝓝 ((s,t),(a,s)),
      let center := K.curve z.1.2-K.curve t
      let B := cthickening eps (sites K a t (Ico 0 p))
      let C := cthickening eps (sites K a t (Ioc p 1))
      Disjoint (sweep center B) (privateArc K t z.2 ∪ C) ∧
      Disjoint (sweep center (privateArc K t z.1)) C :=
  PhysicalWall.nearby_private_protection K ha ht exposed
    (D.aligned_original ha ht noHexagon) hu hp hit

theorem fixed_event_protected_splittings_original
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c i : ℝ}
    (D : StationaryInteriorGeometry (affineKnot K F) a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHexagon : ¬HasTrefoilHexagon K)
    (site : i ∈ physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∃ p ∈ Ioo (0:ℝ) 1, K.curve i-K.curve t = p • axis K a t ∧
      ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
        dist (eventMarks E i) ((a,i),(i,t)) < ρ ∧
        ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z :=
  PhysicalWall.fixed_event_protected_splittings_of_aligned ha ht exposed knotted noHexagon
    (D.aligned_original ha ht noHexagon) site windows

end StationaryInteriorGeometry
end Cone
end
end Trefoil
