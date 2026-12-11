import IntrexagonOriginalArcCone436
import ReversePrivateProtection

/-!
# Good cutting planes with two distinguished original points

The fixed-return argument needs to exclude collinear triples only when a triple
contains one of the return endpoints.  This file keeps that hypothesis separate
from the older, stronger `OneHole.Extraction.GoodCut`.

The auxiliary closures below concern the two original source arcs.  They do not
assert clearance for an earlier path after arbitrary chord replacements.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private independent_three ind_last from GoodPlaneExtraction
open private opposite_sides_disjoint from TransferGeometry
open private reverse_deriv from ReversePrivateProtection
noncomputable section

/-- A cutting plane with transversality everywhere and noncollinearity only
for triples containing one of its two distinguished source parameters. -/
structure AnchoredGoodCut (K : AnalyticKnot) (a b : ℝ) where
  normal : Space →L[ℝ] ℝ
  level : ℝ
  left_hit : normal (K.curve a) = level
  right_hit : normal (K.curve b) = level
  transverse : ∀ t, normal (K.curve t) = level → normal (deriv K.curve t) ≠ 0
  noThree : ∀ x y z,
    (x = a ∨ x = b ∨ y = a ∨ y = b ∨ z = a ∨ z = b) →
    normal (K.curve x) = level → normal (K.curve y) = level →
    normal (K.curve z) = level → K.curve y ≠ K.curve x →
    K.curve z ≠ K.curve x → K.curve z ≠ K.curve y →
    LinearIndependent ℝ ![K.curve y-K.curve x, K.curve z-K.curve x]

namespace AnchoredGoodCut

/-- A globally good plane supplies an anchored one; the converse is not used. -/
def ofGoodCut {K : AnalyticKnot} {a b : ℝ} (G : GoodCut K)
    (ha : G.normal (K.curve a) = G.level)
    (hb : G.normal (K.curve b) = G.level) : AnchoredGoodCut K a b where
  normal := G.normal
  level := G.level
  left_hit := ha
  right_hit := hb
  transverse := G.transverse
  noThree x y z _ := G.noThree x y z

/-- Exchanging the distinguished endpoints does not strengthen the plane. -/
def swap {K : AnalyticKnot} {a b : ℝ} (G : AnchoredGoodCut K a b) :
    AnchoredGoodCut K b a where
  normal := G.normal
  level := G.level
  left_hit := G.right_hit
  right_hit := G.left_hit
  transverse := G.transverse
  noThree x y z anchored := G.noThree x y z (by tauto)

/-- The condition concerns original points, independently of which lift of a
periodic source parameter represents an anchor. -/
theorem noThree_of_point_anchor {K : AnalyticKnot} {a b : ℝ}
    (G : AnchoredGoodCut K a b) (x y z : ℝ)
    (anchored : K.curve x = K.curve a ∨ K.curve x = K.curve b ∨
      K.curve y = K.curve a ∨ K.curve y = K.curve b ∨
      K.curve z = K.curve a ∨ K.curve z = K.curve b)
    (hx : G.normal (K.curve x) = G.level)
    (hy : G.normal (K.curve y) = G.level)
    (hz : G.normal (K.curve z) = G.level)
    (yx : K.curve y ≠ K.curve x) (zx : K.curve z ≠ K.curve x)
    (zy : K.curve z ≠ K.curve y) :
    LinearIndependent ℝ ![K.curve y-K.curve x, K.curve z-K.curve x] := by
  rcases anchored with h | h | h | h | h | h
  · have rule := G.noThree a y z (by tauto)
    rw [←h] at rule
    exact rule hx hy hz yx zx zy
  · have rule := G.noThree b y z (by tauto)
    rw [←h] at rule
    exact rule hx hy hz yx zx zy
  · have rule := G.noThree x a z (by tauto)
    rw [←h] at rule
    exact rule hx hy hz yx zx zy
  · have rule := G.noThree x b z (by tauto)
    rw [←h] at rule
    exact rule hx hy hz yx zx zy
  · have rule := G.noThree x y a (by tauto)
    rw [←h] at rule
    exact rule hx hy hz yx zx zy
  · have rule := G.noThree x y b (by tauto)
    rw [←h] at rule
    exact rule hx hy hz yx zx zy

/-- Changing either lift of an anchor preserves the geometric plane condition. -/
def reanchor {K : AnalyticKnot} {a b a' b' : ℝ} (G : AnchoredGoodCut K a b)
    (ha : K.curve a' = K.curve a) (hb : K.curve b' = K.curve b) :
    AnchoredGoodCut K a' b' where
  normal := G.normal
  level := G.level
  left_hit := by rw [ha]; exact G.left_hit
  right_hit := by rw [hb]; exact G.right_hit
  transverse := G.transverse
  noThree x y z anchored := G.noThree_of_point_anchor x y z (by
    rcases anchored with h | h | h | h | h | h <;> simp_all)

theorem normal_ne_zero {K : AnalyticKnot} {a b : ℝ} (G : AnchoredGoodCut K a b) :
    G.normal ≠ 0 := by
  intro h
  have bad := G.transverse a G.left_hit
  simp [h] at bad

/-- Reversing source orientation also exchanges the return endpoints. -/
def reverse {K : AnalyticKnot} {a b : ℝ} (G : AnchoredGoodCut K a b) :
    AnchoredGoodCut (EndpointBall.reverseSource K) (-b) (-a) where
  normal := G.normal
  level := G.level
  left_hit := by simpa [EndpointBall.reverseSource] using G.right_hit
  right_hit := by simpa [EndpointBall.reverseSource] using G.left_hit
  transverse t ht := by
    rw [reverse_deriv, map_neg]
    exact neg_ne_zero.mpr (G.transverse (-t) ht)
  noThree x y z anchored hx hy hz yx zx zy := by
    apply G.noThree (-x) (-y) (-z) ?_ hx hy hz yx zx zy
    rcases anchored with h | h | h | h | h | h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))

/-- A third original point cannot lie on an anchored original secant. -/
theorem third_point_off_secant {K : AnalyticKnot} {a b x y t : ℝ}
    (G : AnchoredGoodCut K a b)
    (anchored : x = a ∨ x = b ∨ y = a ∨ y = b)
    (hx : G.normal (K.curve x) = G.level)
    (hy : G.normal (K.curve y) = G.level)
    (yx : K.curve y ≠ K.curve x) (tx : K.curve t ≠ K.curve x)
    (ty : K.curve t ≠ K.curve y) (k : ℝ) :
    K.curve t ≠ edge (K.curve x) (K.curve y) k := by
  intro eq
  have repr : K.curve t-K.curve x = k • (K.curve y-K.curve x) := by
    rw [eq]; unfold edge; module
  have ht : G.normal (K.curve t) = G.level := by
    simp [eq, edge, hx, hy]; ring
  have ind := G.noThree x y t (by tauto) hx hy ht yx tx ty
  have impossible := Fintype.linearIndependent_iff.mp ind ![-k,1]
    (by simp [Fin.sum_univ_two, repr]) 1
  norm_num at impossible

/-- Closing an original source arc by an anchored secant creates no additional
intersection between the original arc and the open closing segment. -/
theorem simple_of_hits {K : AnalyticKnot} {a b u v : ℝ}
    (G : AnchoredGoodCut K a b) (anchored : u = a ∨ u = b ∨ v = a ∨ v = b)
    (uv : u < v) (short : v < u+1)
    (hu : G.normal (K.curve u) = G.level)
    (hv : G.normal (K.curve v) = G.level) : simpleClosure K u v := by
  have ne := curve_distinct_short K uv short
  apply Set.disjoint_left.mpr
  rintro _ ⟨k, hk, rfl⟩ ⟨t, ht, eq⟩
  have repr : K.curve t-K.curve u = (1-k) • (K.curve v-K.curve u) := by
    rw [eq]; unfold edge; module
  have repr' : K.curve t-K.curve v = (-k) • (K.curve v-K.curve u) := by
    rw [eq]; unfold edge; module
  have tu := sub_ne_zero.mp
    (repr ▸ smul_ne_zero (sub_ne_zero.mpr hk.2.ne') (sub_ne_zero.mpr ne))
  have tv := sub_ne_zero.mp
    (repr' ▸ smul_ne_zero (neg_ne_zero.mpr hk.1.ne') (sub_ne_zero.mpr ne))
  have on : G.normal (K.curve t) = G.level := by simp [eq, edge, hv, hu]; ring
  have ind := G.noThree u v t (by tauto) hu hv on ne tu tv
  have h := Fintype.linearIndependent_iff.mp ind ![-(1-k),1]
    (by simp [Fin.sum_univ_two, repr]; module) 1
  norm_num at h

end AnchoredGoodCut

/-- The original points A,C,D,F at one proper crossing of a fixed return. -/
structure OriginalArcCut (K : AnalyticKnot) (a l r b : ℝ)
    (G : AnchoredGoodCut K a b) : Prop where
  order : a < l ∧ l < r ∧ r < b ∧ b < a+1
  hits : G.normal (K.curve l) = G.level ∧ G.normal (K.curve r) = G.level
  crosses : ∃ v ∈ Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1,
    edge (K.curve l) (K.curve r) v = edge (K.curve a) (K.curve b) w

namespace OriginalArcCut

/-- Existing globally good original cuts remain usable. -/
theorem ofGoodCut {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OneHole.Extraction.OriginalArcCut K a l r b G) :
    OriginalArcCut K a l r b (AnchoredGoodCut.ofGoodCut G cut.hits.1 cut.hits.2.2.2) :=
  ⟨cut.order, ⟨cut.hits.2.1, cut.hits.2.2.1⟩, cut.crosses⟩

/-- Plane transversality and the proper crossing give an independent frame. -/
theorem transverse {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) :
    LinearIndependent ℝ ![deriv K.curve b, K.curve r-K.curve l, K.curve b-K.curve a] := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  obtain ⟨gl, gr⟩ := cut.hits
  have ga := G.left_hit
  have gb := G.right_hit
  obtain ⟨v, hv, w, hw, cross⟩ := cut.crosses
  have base := G.noThree l r a (by tauto) gl gr ga
    (curve_distinct_short K lr (by linarith))
    (curve_distinct_short K al (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith)).symm
  have rel : K.curve a-K.curve l =
      v • (K.curve r-K.curve l)-w • (K.curve b-K.curve a) := by
    calc
      _ = v • (K.curve r-K.curve l)-w • (K.curve b-K.curve a) +
          (edge (K.curve a) (K.curve b) w-edge (K.curve l) (K.curve r) v) := by
            unfold edge; module
      _ = _ := by rw [cross, sub_self, add_zero]
  have dirs : LinearIndependent ℝ ![K.curve r-K.curve l, K.curve b-K.curve a] := by
    apply Fintype.linearIndependent_iff.mpr
    intro k eq i
    simp only [Fin.sum_univ_two] at eq
    change k 0 • (K.curve r-K.curve l)+k 1 • (K.curve b-K.curve a) = 0 at eq
    have dep : (w*k 0+v*k 1) • (K.curve r-K.curve l) +
        (-k 1) • (K.curve a-K.curve l) = 0 := by
      rw [rel]
      calc
        _ = w • (k 0 • (K.curve r-K.curve l)+k 1 • (K.curve b-K.curve a)) := by module
        _ = 0 := by rw [eq, smul_zero]
    have coeff := Fintype.linearIndependent_iff.mp base ![w*k 0+v*k 1,-k 1]
      (by simpa [Fin.sum_univ_two] using dep)
    have k1 : k 1 = 0 := by simpa using coeff 1
    have k0 : k 0 = 0 := by
      have h : w*k 0 = 0 := by simpa [k1] using coeff 0
      exact (mul_eq_zero.mp h).resolve_left hw.1.ne'
    fin_cases i
    · exact k0
    · exact k1
  exact independent_three (G.transverse b gb)
    (by rw [map_sub, gr, gl, sub_self]) (by rw [map_sub, gb, ga, sub_self]) dirs

theorem first_simple {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) : simpleClosure K a l := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  exact G.simple_of_hits (by tauto) al (by linarith) G.left_hit cut.hits.1

theorem second_simple {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) : simpleClosure K r b := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  exact G.simple_of_hits (by tauto) rb (by linarith) cut.hits.2 G.right_hit

/-- The two original arcs closed by AC and DF are disjoint. -/
theorem disjoint_loops {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) : Disjoint (closedArc K a l) (closedArc K r b) := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  obtain ⟨gl, gr⟩ := cut.hits
  have ga := G.left_hit
  have gb := G.right_hit
  obtain ⟨v, hv, w, hw, cross⟩ := cut.crosses
  have corners := opposite_sides_disjoint hv hw cross cut.transverse
  apply Set.disjoint_left.mpr
  intro z z₁ z₂
  rcases z₁ with ⟨s, hs, rfl⟩ | ch
  · rcases z₂ with ⟨u, hu, eq⟩ | ⟨k, _, eq⟩
    · exact curve_distinct_short K (by linarith [hu.1,hs.2] : s < u)
        (by linarith [hu.2,hs.1]) eq
    · exact G.third_point_off_secant (by tauto) gb gr
        (curve_distinct_short K rb (by linarith)).symm
        (curve_distinct_short K (by linarith [hs.2] : s < b) (by linarith [hs.1])).symm
        (curve_distinct_short K (by linarith [hs.2] : s < r) (by linarith [hs.1])).symm k eq.symm
  · rcases z₂ with ⟨u, hu, rfl⟩ | ch₂
    · obtain ⟨k, _, eq⟩ := ch
      exact G.third_point_off_secant (by tauto) gl ga
        (curve_distinct_short K al (by linarith)).symm
        (curve_distinct_short K (by linarith [hu.1] : l < u) (by linarith [hu.2]))
        (curve_distinct_short K (by linarith [hu.1] : a < u) (by linarith [hu.2])) k eq.symm
    · exact Set.disjoint_left.mp corners ch ch₂

/-- The old extraction geometry is available without the old global `GoodCut`. -/
theorem geometry {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) : CutGeometry K a l r b :=
  ⟨cut.order.1, cut.order.2.1, cut.order.2.2.1, cut.order.2.2.2,
    cut.crosses, ⟨b, by simp, cut.transverse⟩, cut.disjoint_loops⟩

/-- The same original crossing is available after source reversal. -/
theorem reverse {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) :
    OriginalArcCut (EndpointBall.reverseSource K) (-b) (-r) (-l) (-a) G.reverse := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  obtain ⟨gl, gr⟩ := cut.hits
  obtain ⟨v, hv, w, hw, cross⟩ := cut.crosses
  refine ⟨⟨neg_lt_neg rb, neg_lt_neg lr, neg_lt_neg al, by linarith⟩, ?_, ?_⟩
  · simpa [AnchoredGoodCut.reverse, EndpointBall.reverseSource] using And.intro gr gl
  · refine ⟨1-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      1-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩
    simpa only [EndpointBall.reverseSource, neg_neg, EndpointBall.revEdge] using cross

end OriginalArcCut

theorem reverse_originalArc (K : AnalyticKnot) (u v : ℝ) :
    originalArc (EndpointBall.reverseSource K) (-v) (-u) = originalArc K u v :=
  EndpointBall.revArc K u v

/-- A zero-scale original-cone contact is not coplanar with A,D,F. -/
theorem exclude_coplanar_contact {K : AnalyticKnot} {a l r b s f z : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (hr : G.normal (K.curve r) = G.level)
    (hs : s ∈ Ioo a l) (hf : f ∈ Icc r b) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve f = edge (K.curve a) (K.curve s) z)
    (bad : ¬LinearIndependent ℝ
      ![K.curve a-K.curve b, K.curve r-K.curve b, K.curve f-K.curve b]) : False := by
  have al := pair.al
  have lr := pair.lr
  have rb := pair.rb
  have short := pair.span
  have ab := (al.trans lr).trans rb
  have ha := G.left_hit
  have hb := G.right_hit
  have base := G.noThree b a r (by tauto) hb ha hr
    (curve_distinct_short K ab short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have onF : G.normal (K.curve f) = G.level := by
    by_contra off
    exact bad (ind_last base (by rw [map_sub, ha, hb, sub_self])
      (by rw [map_sub, hr, hb, sub_self]) (by rwa [map_sub, hb, sub_ne_zero]))
  have eq := congrArg G.normal hit
  simp only [edge, map_add, map_smul, smul_eq_mul, ha, onF] at eq
  have zero : z*(G.normal (K.curve s)-G.level) = 0 := by linear_combination -eq
  have onS := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hz.1.ne')
  have tri := G.noThree a s f (by tauto) ha onS onF
    (curve_distinct_short K hs.1 (by linarith [hs.2]))
    (curve_distinct_short K (by linarith [hf.1]) (by linarith [hf.2]))
    (curve_distinct_short K (by linarith [hs.2,hf.1]) (by linarith [hf.2,hs.1]))
  have dep : z • (K.curve s-K.curve a)+(-1 : ℝ) • (K.curve f-K.curve a) = 0 := by
    rw [hit]; unfold edge; module
  have impossible := Fintype.linearIndependent_iff.mp tri ![z,-1]
    (by simpa [Fin.sum_univ_two] using dep) 1
  norm_num at impossible

end
end Trefoil.FixedReturn
