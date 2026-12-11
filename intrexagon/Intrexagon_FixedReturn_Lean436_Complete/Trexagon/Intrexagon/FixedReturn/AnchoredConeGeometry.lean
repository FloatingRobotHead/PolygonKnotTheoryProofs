import Intrexagon.FixedReturn.AnchoredGeometry

/-!
# Uniform geometry of original-arc cone collisions

Compactness gives one positive scale bound for every collision.  The hypotheses
use only the two anchored noncollinearity conditions, and the cone generators
and contracted points remain on the original source arcs.

The endpoint in this file is the existing `CurvedSix` geometric certificate.
It does not assume a recognition theorem for this weaker plane condition.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private limit_edges_clear curved_unique misses_open from ExtractFromLoops
noncomputable section

private theorem zero_scale_geometry {K : AnalyticKnot} {a l r b s f z : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (hr : G.normal (K.curve r) = G.level)
    (hs : s ∈ Icc a l) (hf : f ∈ Icc r b) (hz : z ∈ Icc (0 : ℝ) 1)
    (hit : edge (K.curve a) (K.curve s) z = K.curve f) :
    s ∈ Ioo a l ∧ f ∈ Ioo r b ∧ z ∈ Ioo (0 : ℝ) 1 ∧
    LinearIndependent ℝ ![K.curve a-K.curve b, K.curve r-K.curve b, K.curve f-K.curve b] ∧
    MissesDisk (K.curve a) (K.curve l) (K.curve f) (K.curve b) (K.curve r) ∧
    MissesDisk (K.curve s) (K.curve l) (K.curve f) (K.curve b) (K.curve r) := by
  have off : K.curve f ∉ closedArc K a l := fun h =>
    Set.disjoint_left.mp pair.apart h (Or.inl (mem_image_of_mem _ hf))
  have hA : K.curve a ∈ closedArc K a l := Or.inl ⟨a, ⟨le_rfl, pair.al.le⟩, rfl⟩
  have hE : K.curve s ∈ closedArc K a l := Or.inl (mem_image_of_mem _ hs)
  have zi : z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
    · intro e
      exact off (by simpa [←hit, ←e, edge] using! hA)
    · intro e
      exact off (by simpa [←hit, e, edge] using! hE)
  have si : s ∈ Ioo a l := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · intro e
      apply off
      rw [←hit, ←e]
      convert! hA using 1; unfold edge; module
    · intro e
      apply off
      rw [←hit, e]
      exact Or.inr ⟨1-z, ⟨by linarith [zi.2], by linarith [zi.1]⟩,
        by unfold edge; module⟩
  have ind : LinearIndependent ℝ
      ![K.curve a-K.curve b, K.curve r-K.curve b, K.curve f-K.curve b] := by
    by_contra bad
    exact exclude_coplanar_contact pair G hr si hf zi hit.symm bad
  have fi : f ∈ Ioo r b := by
    refine ⟨lt_of_le_of_ne hf.1 ?_, lt_of_le_of_ne hf.2 ?_⟩
    · intro e
      have impossible := Fintype.linearIndependent_iff.mp ind ![0,1,-1]
        (by simp [Fin.sum_univ_three, ←e]) 1
      norm_num at impossible
    · intro e
      have impossible := Fintype.linearIndependent_iff.mp ind ![0,0,1]
        (by simp [Fin.sum_univ_three, e]) 2
      norm_num at impossible
  obtain ⟨v, hv, w, _, cross⟩ := pair.cross
  exact ⟨si, fi, zi, ind, limit_edges_clear hv zi cross hit.symm ind⟩

/-- Every sufficiently small original-arc collision has strict source and
radial parameters and the full curved geometry certificate. -/
theorem curved_geometry_at_all_small_scales {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (hr : G.normal (K.curve r) = G.level) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      ∀ s ∈ Icc a l, ∀ f ∈ Icc r b, ∀ z ∈ Icc (0 : ℝ) 1,
      edge (K.curve a) (K.curve s) z =
        (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f →
      s ∈ Ioo a l ∧ f ∈ Ioo r b ∧ z ∈ Ioo (0 : ℝ) 1 ∧
        CurvedGeometryAt K a l r b s f z ε := by
  classical
  let box : Set (ℝ × ℝ × ℝ) := Icc a l ×ˢ (Icc r b ×ˢ Icc (0 : ℝ) 1)
  let lhs (p : ℝ × (ℝ × ℝ × ℝ)) := edge (K.curve a) (K.curve p.2.1) p.2.2.2
  let rhs (p : ℝ × (ℝ × ℝ × ℝ)) :=
    (p.1/2) • K.curve b+(p.1/2) • K.curve r+(1-p.1) • K.curve p.2.2.1
  let good (p : ℝ × ℝ × ℝ) :=
    p.1 ∈ Ioo a l ∧ p.2.1 ∈ Ioo r b ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧
    LinearIndependent ℝ ![K.curve a-K.curve b, K.curve r-K.curve b, K.curve p.2.1-K.curve b] ∧
    MissesDisk (K.curve a) (K.curve l) (K.curve p.2.1) (K.curve b) (K.curve r) ∧
    MissesDisk (K.curve p.1) (K.curve l) (K.curve p.2.1) (K.curve b) (K.curve r)
  have ck := (K.analytic.contDiff (n := 1)).continuous
  have lc : Continuous lhs := by unfold lhs edge; fun_prop
  have rc : Continuous rhs := by unfold rhs; fun_prop
  have gc : IsOpen {p | good p} := by
    have ci : Continuous (fun p : ℝ × ℝ × ℝ =>
        ![K.curve a-K.curve b, K.curve r-K.curve b, K.curve p.2.1-K.curve b]) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have ca : Continuous (fun p : ℝ × ℝ × ℝ =>
        ((K.curve a, K.curve l), K.curve p.2.1)) := by fun_prop
    have ce : Continuous (fun p : ℝ × ℝ × ℝ =>
        ((K.curve p.1, K.curve l), K.curve p.2.1)) := by fun_prop
    exact (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd.fst).inter
        ((isOpen_Ioo.preimage continuous_snd.snd).inter
          ((isOpen_setOfPred_linearIndependent.preimage ci).inter
            (((misses_open _ _).preimage ca).inter ((misses_open _ _).preimage ce)))))
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ box,
      lhs (ε, p) = rhs (ε, p) → good p := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    intro p hp
    by_cases hit : lhs (0, p) = rhs (0, p)
    · have h0 : edge (K.curve a) (K.curve p.1) p.2.2 = K.curve p.2.1 := by
        simpa [lhs, rhs] using! hit
      have gp : good p := zero_scale_geometry pair G hr hp.1 hp.2.1 hp.2.2 h0
      have gn : ∀ᶠ q : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, p), good q.2 :=
        (continuous_snd.tendsto (0, p)).eventually (gc.mem_nhds gp)
      filter_upwards [gn] with q hq
      exact fun _ => hq
    · have hn : ∀ᶠ q : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, p), lhs q ≠ rhs q :=
        (isClosed_eq lc rc).isOpen_compl.mem_nhds hit
      filter_upwards [hn] with q hq
      exact fun eq => (hq eq).elim
  obtain ⟨d, dp, all⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min d 1, ⟨lt_min dp zero_lt_one, min_le_right _ _⟩, ?_⟩
  intro ε he s hs f hf z hz hit
  have small : ε ∈ ball (0 : ℝ) d := by
    simpa [Real.dist_eq, abs_of_pos he.1] using! he.2.trans_le (min_le_left d 1)
  obtain ⟨si, fi, zi, ind, missA, missE⟩ := all small (s, f, z) ⟨hs, hf, hz⟩ hit
  exact ⟨si, fi, zi, hit, ind, missA, missE, curved_unique ind hit⟩

/-- A cone collision gives the original six-point geometry at every sufficiently
small positive scale, under anchored goodness alone. -/
theorem original_arc_collision_curvedSix {K : AnalyticKnot} {a l r b : ℝ}
    {G : AnchoredGoodCut K a b} (cut : OriginalArcCut K a l r b G) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      ¬Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
        (shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε '' originalArc K r b) →
      CurvedSix K a l r b := by
  obtain ⟨δ, hd, geom⟩ := curved_geometry_at_all_small_scales cut.geometry G cut.hits.2
  refine ⟨δ, hd, ?_⟩
  intro ε he intersects
  obtain ⟨_, ⟨z, hz, _, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨f, hf, rfl⟩, eq⟩ :=
    Set.not_disjoint_iff.mp intersects
  have hit : edge (K.curve a) (K.curve s) z =
      (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f := by
    calc
      _ = shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε (K.curve f) := eq.symm
      _ = _ := by unfold shifted; module
  obtain ⟨si, fi, zi, cert⟩ := geom ε he s hs f hf z hz hit
  exact ⟨s, si, f, fi, z, zi, ε, ⟨he.1, he.2.trans_le hd.2⟩, cert⟩

end
end Trefoil.FixedReturn
