import TrexagonCompat
import NearbyQuad

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

private theorem third_point_off_secant {K : AnalyticKnot} (G : GoodCut K) {x y t : ℝ}
    (hx : G.normal (K.curve x) = G.level) (hy : G.normal (K.curve y) = G.level)
    (yx : K.curve y ≠ K.curve x) (tx : K.curve t ≠ K.curve x)
    (ty : K.curve t ≠ K.curve y) (k : ℝ) : K.curve t ≠ edge (K.curve x) (K.curve y) k := by
  intro eq
  have repr : K.curve t - K.curve x = k • (K.curve y - K.curve x) := by
    rw [eq]; unfold edge; module
  have ht : G.normal (K.curve t) = G.level := by simp [eq,edge,hx,hy]; ring
  have ind := G.noThree x y t hx hy ht yx tx ty
  have impossible := Fintype.linearIndependent_iff.mp ind ![-k,1]
    (by simp [Fin.sum_univ_two,repr]) 1
  norm_num at impossible

private theorem opposite_sides_disjoint {A B P Q V : Space} {v w : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cross : edge P Q v = edge A B w)
    (ind : LinearIndependent ℝ ![V,Q-P,B-A]) :
    Disjoint (edge P A '' Icc 0 1) (edge B Q '' Icc 0 1) := by
  let X := edge P Q v
  have separate := (Tangle.oriented_connectors A B P Q X V hv hw rfl cross ind 1 zero_lt_one).2.2
  apply separate.mono
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨1-2*s,?_⟩
    rw [Tangle.corner_straight X A P (show 1-2*s ∈ Icc (-1:ℝ) 1 by constructor <;> linarith [hs.1,hs.2])]
    unfold edge; module
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨2*s-1,?_⟩
    rw [Tangle.corner_straight X B Q (show 2*s-1 ∈ Icc (-1:ℝ) 1 by constructor <;> linarith [hs.1,hs.2])]
    unfold edge; module

theorem private_loops_disjoint {K : AnalyticKnot} (G : GoodCut K) {a l r b t v w : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (ga : G.normal (K.curve a)=G.level) (gl : G.normal (K.curve l)=G.level)
    (gr : G.normal (K.curve r)=G.level) (gb : G.normal (K.curve b)=G.level)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cross : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (ind : LinearIndependent ℝ ![deriv K.curve t,K.curve r-K.curve l,K.curve b-K.curve a]) :
    Disjoint (closedArc K a l) (closedArc K r b) := by
  have corners := opposite_sides_disjoint hv hw cross ind
  apply Set.disjoint_left.mpr
  intro z z₁ z₂
  rcases z₁ with ⟨s,hs,rfl⟩|ch
  · rcases z₂ with ⟨u,hu,eq⟩|⟨k,_,eq⟩
    · exact curve_distinct_short K (by linarith [hu.1,hs.2] : s<u) (by linarith [hu.2,hs.1]) eq
    · exact third_point_off_secant G gb gr (curve_distinct_short K rb (by linarith)).symm
        (curve_distinct_short K (by linarith [hs.2] : s<b) (by linarith [hs.1])).symm
        (curve_distinct_short K (by linarith [hs.2] : s<r) (by linarith [hs.1])).symm k eq.symm
  · rcases z₂ with ⟨u,hu,rfl⟩|ch₂
    · obtain ⟨k,_,eq⟩ := ch
      exact third_point_off_secant G gl ga (curve_distinct_short K al (by linarith)).symm
        (curve_distinct_short K (by linarith [hu.1] : l<u) (by linarith [hu.2]))
        (curve_distinct_short K (by linarith [hu.1] : a<u) (by linarith [hu.2])) k eq.symm
    · exact Set.disjoint_left.mp corners ch ch₂

end
end Trefoil.OneHole.Extraction
