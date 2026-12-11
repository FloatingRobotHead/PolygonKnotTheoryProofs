import TrexagonCompat
import PrivateRadialClearance

/-!
# Uniform clearance for a private cut

The quantifier is uniform: in the absence of an inscribed trefoil, every
sufficiently small positive midpoint contraction clears the original cone.
The argument uses compactness of the closed source-parameter box. It does not
choose a collision sequence or pass to a convergent subsequence.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private limit_edges_clear curved_unique misses_open from ExtractFromLoops
open private compact_sweep sweep_union from PrivateRadialClearance
noncomputable section

/-- A single displaced cone intersection already lies on original open arcs,
unless the uncontracted cone meets the artificial closing side. -/
theorem extraction_of_single_displaced_hit {K : AnalyticKnot} {a l r b ε : ℝ}
    (al : a < l) (rb : r < b) (he : ε ∈ Ioo (0 : ℝ) 1)
    (clear : Disjoint (closedArc K a l)
      (shifted ((1/2 : ℝ) • (K.curve b + K.curve r)) ε '' closedArc K r b))
    (hit : ¬Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l))
      (shifted ((1/2 : ℝ) • (K.curve b + K.curve r)) ε '' closedArc K r b)) :
    SideHit K a l r b ∨ CurvedHit K a l r b ε := by
  classical
  let A := K.curve a
  let L := K.curve l
  let B := K.curve b
  let R := K.curve r
  let S := closedArc K a l
  let T := closedArc K r b
  let M := (1/2 : ℝ) • (B + R)
  have ha : A ∈ S := Or.inl ⟨a, ⟨le_rfl, al.le⟩, rfl⟩
  by_cases side : SideHit K a l r b
  · exact Or.inl side
  apply Or.inr
  obtain ⟨_, ⟨t, ht, x, hx, rfl⟩, y, hy, eq⟩ := Set.not_disjoint_iff.mp hit
  have posEq : edge A x t = shifted M ε y := eq.symm
  have outside : edge A x t ∉ S := by
    intro mem
    exact Set.disjoint_left.mp clear mem ⟨y, hy, eq⟩
  have ti : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      exact outside (by simpa [edge] using! ha)
    · rintro rfl
      exact outside (by simpa [edge] using! hx)
  have base (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : edge A (edge L A c) t ∈ S := by
    apply Or.inr
    refine ⟨1-t*(1-c), ⟨?_, ?_⟩, ?_⟩
    · nlinarith [mul_nonneg ht.1 hc.1, ht.2]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hc.2)]
    · unfold edge; module
  obtain ⟨s, hs, ex⟩ : ∃ s ∈ Ioo a l, K.curve s = x := by
    rcases hx with ⟨s, hs, rfl⟩ | ⟨c, hc, rfl⟩
    · refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
      · rintro rfl
        exact outside (by convert! ha using 1; unfold edge A; module)
      · rintro rfl
        exact outside (by simpa [edge] using! base 0 (by simp))
    · exact (outside (base c hc)).elim
  have avoid (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (e : y = edge B R c) : False := by
    apply side
    refine ⟨s, hs, t, ti, (1-ε)*c+ε/2, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr he.2.le) hc.1, he.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr he.2.le) (sub_nonneg.mpr hc.2), he.1]
    · rw [ex, posEq, e]; unfold shifted M edge; module
  rcases hy with ⟨f, hf, rfl⟩ | ⟨c, hc, e⟩
  · have fi : f ∈ Ioo r b := by
      refine ⟨lt_of_le_of_ne hf.1 ?_, lt_of_le_of_ne hf.2 ?_⟩
      · rintro rfl
        exact avoid 1 (by simp) (by simp [edge, R])
      · rintro rfl
        exact avoid 0 (by simp) (by simp [edge, B])
    exact ⟨s, hs, f, fi, t, ti,
      ex ▸ posEq.trans (shifted_midpoint_weights R B _ he).2.2.2⟩
  · exact (avoid c hc e.symm).elim

/-- Every zero-scale collision in the closed parameter box has the strict
geometric properties used by the curved recognition theorem. -/
private theorem zero_scale_curved_geometry {K : AnalyticKnot} {a l r b s f z : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a) = G.level)
    (hr : G.normal (K.curve r) = G.level)
    (hb : G.normal (K.curve b) = G.level)
    (hs : s ∈ Icc a l) (hf : f ∈ Icc r b) (hz : z ∈ Icc (0 : ℝ) 1)
    (hit : edge (K.curve a) (K.curve s) z = K.curve f) :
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
    exact exclude_coplanar_contact_of_geometry pair G ha hr hb si hf zi hit.symm bad
  obtain ⟨v, hv, w, _, cross⟩ := pair.cross
  exact ⟨ind, limit_edges_clear hv zi cross hit.symm ind⟩

/-- Uniform one-scale curved extraction. Compactness is applied once to the
closed source box; the conclusion holds at every sufficiently small scale. -/
theorem curved_geometry_at_all_small_scales {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a) = G.level)
    (hr : G.normal (K.curve r) = G.level)
    (hb : G.normal (K.curve b) = G.level) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      ∀ s ∈ Ioo a l, ∀ f ∈ Ioo r b, ∀ z ∈ Ioo (0 : ℝ) 1,
      edge (K.curve a) (K.curve s) z =
        (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f →
      CurvedGeometryAt K a l r b s f z ε := by
  classical
  let box : Set (ℝ × ℝ × ℝ) := Icc a l ×ˢ (Icc r b ×ˢ Icc (0 : ℝ) 1)
  let lhs (p : ℝ × (ℝ × ℝ × ℝ)) := edge (K.curve a) (K.curve p.2.1) p.2.2.2
  let rhs (p : ℝ × (ℝ × ℝ × ℝ)) :=
    (p.1/2) • K.curve b+(p.1/2) • K.curve r+(1-p.1) • K.curve p.2.2.1
  let good (p : ℝ × ℝ × ℝ) :=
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
    exact (isOpen_setOfPred_linearIndependent.preimage ci).inter
      (((misses_open _ _).preimage ca).inter ((misses_open _ _).preimage ce))
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ box,
      lhs (ε, p) = rhs (ε, p) → good p := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    intro p hp
    by_cases hit : lhs (0, p) = rhs (0, p)
    · have h0 : edge (K.curve a) (K.curve p.1) p.2.2 = K.curve p.2.1 := by
        simpa [lhs, rhs] using! hit
      have gp : good p := zero_scale_curved_geometry pair G ha hr hb hp.1 hp.2.1 hp.2.2 h0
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
  have geom := all small (s, f, z)
    ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hf, Ioo_subset_Icc_self hz⟩ hit
  exact ⟨hit, geom.1, geom.2.1, geom.2.2, curved_unique geom.1 hit⟩

/-- Each sufficiently small displaced curved intersection supplies an
inscribed trefoil by the existing pointwise geometric recognition. -/
theorem trexagon_of_small_curved_hit {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a) = G.level)
    (hr : G.normal (K.curve r) = G.level)
    (hb : G.normal (K.curve b) = G.level) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      CurvedHit K a l r b ε → HasTrefoilHexagon K := by
  obtain ⟨δ, hd, all⟩ := curved_geometry_at_all_small_scales pair G ha hr hb
  refine ⟨δ, hd, ?_⟩
  intro ε he
  rintro ⟨s, hs, f, hf, z, hz, hit⟩
  have six : CurvedSix K a l r b :=
    ⟨s, hs, f, hf, z, hz, ε, ⟨he.1, he.2.trans_le hd.2⟩, all ε he s hs f hf z hz hit⟩
  exact CurvedModel.curved_target_of_piercing pair G ha hr hb
    (curved_rims_single_piercing six) SideDiagram.standard_torus_identification

/-- Absence of an inscribed trefoil makes every sufficiently small positive
midpoint contraction clear the original cone. -/
theorem private_radial_clear_at_all_small_scales {K : AnalyticKnot} {a l r b : ℝ}
    {G : GoodCut K} (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l))
        (shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε '' closedArc K r b) := by
  obtain ⟨ha, _, hr, hb⟩ := cut.hits
  obtain ⟨d, hd, curved⟩ := trexagon_of_small_curved_hit cut.geometry G ha hr hb
  obtain ⟨e, ep, near⟩ := Metric.mem_nhds_iff.mp
    (disjoint_near_shift (compact_source_loop K a l).isClosed
      (compact_source_loop K r b) cut.disjointLoops
      ((1/2 : ℝ) • (K.curve b+K.curve r)))
  refine ⟨min d e, ⟨lt_min hd.1 ep, (min_le_left _ _).trans hd.2⟩, ?_⟩
  intro ε he
  have de : ε ∈ Ioo (0 : ℝ) d := ⟨he.1, he.2.trans_le (min_le_left _ _)⟩
  have ee : ε ∈ ball (0 : ℝ) e := by
    simpa [Real.dist_eq, abs_of_pos he.1] using! he.2.trans_le (min_le_right d e)
  by_contra hit
  rcases extraction_of_single_displaced_hit cut.order.1 cut.order.2.2.1
    ⟨he.1, de.2.trans_le hd.2⟩ (near ee) hit with side | curve
  · exact noHexagon (trexagon_of_private_cut_hits cut (Or.inl side))
  · exact noHexagon (curved ε de curve)


/-- The uniform clearance persists after adjoining the fixed compact corner
and spectator buffers used by the localized ambient motion. -/
theorem protected_radial_clear_at_all_small_scales {K : AnalyticKnot} {a l r b : ℝ}
    {G : GoodCut K} (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    {B C : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l ∪ B))
        (shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε '' (closedArc K r b ∪ C)) := by
  let M := (1/2 : ℝ) • (K.curve b+K.curve r)
  obtain ⟨d, hd, clear⟩ := private_radial_clear_at_all_small_scales cut noHexagon
  have lim := (disjoint_near_shift (compact_sweep _ bC).isClosed
    ((compact_source_loop K r b).union cC) early M).and
    (disjoint_near_shift (compact_sweep _ (compact_source_loop K a l)).isClosed cC late M)
  obtain ⟨e, ep, near⟩ := Metric.mem_nhds_iff.mp lim
  refine ⟨min d e, ⟨lt_min hd.1 ep, (min_le_left _ _).trans hd.2⟩, ?_⟩
  intro ε he
  obtain ⟨bd, ne⟩ := near (show ε ∈ ball (0 : ℝ) e by
    simpa [Real.dist_eq, abs_of_pos he.1] using! he.2.trans_le (min_le_right d e))
  have core := clear ε ⟨he.1, he.2.trans_le (min_le_left d e)⟩
  rw [sweep_union]
  apply disjoint_union_left.mpr
  refine ⟨?_, bd⟩
  rw [image_union]
  exact disjoint_union_right.mpr ⟨core, ne⟩

end
end Trefoil.OneHole.Extraction
