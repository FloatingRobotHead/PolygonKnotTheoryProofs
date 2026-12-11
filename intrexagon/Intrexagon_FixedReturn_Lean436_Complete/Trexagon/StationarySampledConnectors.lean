import TrexagonCompat
import StationaryConnectorLimits

namespace Trefoil.Cone
open Set Filter
open scoped Topology
open private blowup MarkSample.sample_limit from StationaryConeSampling
noncomputable section

def MarkSample.sourcePoint {K : AnalyticKnot} (s : MarkSample K) (e : ℝ) : Space :=
  K.curve (s.time+e^s.power*s.shift)

theorem MarkSample.scaled_endpoint {K : AnalyticKnot} (s : MarkSample K) :
    ScaledEndpoint s.sourcePoint s.point.1 s.point.2.1 s.point.2.2 := by
  have lim := MarkSample.sample_limit s
  have coordinate (j : Fin 3) :=
    (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp lim
  constructor
  · apply (coordinate 0).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp [blowup,Magnification.map,show 0<e from he,MarkSample.sourcePoint,toSpace]
  · apply (coordinate 1).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp [blowup,Magnification.map,show 0<e from he,MarkSample.sourcePoint,toSpace,div_eq_mul_inv,mul_comm]
  · apply (coordinate 2).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp [blowup,Magnification.map,show 0<e from he,MarkSample.sourcePoint,toSpace,div_eq_mul_inv,mul_comm]

theorem sampled_connector_source_side {K : AnalyticKnot} {i x p : ℝ}
    (branch : LateralHit K i x p) (A B : MarkSample K)
    (distinct : B.point.1 ≠ A.point.1)
    (nonzero : (1-(x-A.point.1)/(B.point.1-A.point.1))*A.point.2.2 +
      ((x-A.point.1)/(B.point.1-A.point.1))*B.point.2.2 -
      (((1-(x-A.point.1)/(B.point.1-A.point.1))*A.point.2.1 +
      ((x-A.point.1)/(B.point.1-A.point.1))*B.point.2.1)^2)/(p-x) ≠ 0) :
    let C := (1-(x-A.point.1)/(B.point.1-A.point.1))*A.point.2.2 +
      ((x-A.point.1)/(B.point.1-A.point.1))*B.point.2.2 -
      (((1-(x-A.point.1)/(B.point.1-A.point.1))*A.point.2.1 +
      ((x-A.point.1)/(B.point.1-A.point.1))*B.point.2.1)^2)/(p-x)
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (A.sourcePoint w.1) (B.sourcePoint w.1) u) 0 = K.curve (i+w.2) 0 →
        (edge (A.sourcePoint w.1) (B.sourcePoint w.1) u) 1 = K.curve (i+w.2) 1 →
        0 < C*((edge (A.sourcePoint w.1) (B.sourcePoint w.1) u) 2-K.curve (i+w.2) 2) :=
  connector_source_side branch A.scaled_endpoint B.scaled_endpoint distinct nonzero

end
end Trefoil.Cone
