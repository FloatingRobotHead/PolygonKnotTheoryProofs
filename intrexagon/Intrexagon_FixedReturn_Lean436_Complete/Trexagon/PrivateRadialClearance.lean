import TrexagonCompat
import PrivateCutExtraction

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem compact_sweep (A : Space) {S : Set Space} (hs : IsCompact S) :
    IsCompact (AlignedCut.sweep A S) := by
  have eq : AlignedCut.sweep A S =
      (fun q : ℝ × Space => (1-q.1) • A + q.1 • q.2) '' (Icc 0 1 ×ˢ S) := by
    ext x; constructor
    · rintro ⟨r,hr,y,hy,rfl⟩; exact ⟨(r,y),⟨hr,hy⟩,rfl⟩
    · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩; exact ⟨r,hr,y,hy,rfl⟩
  rw [eq]; exact (isCompact_Icc.prod hs).image (by fun_prop)

private theorem sweep_union (A : Space) (S U : Set Space) :
    AlignedCut.sweep A (S ∪ U) = AlignedCut.sweep A S ∪ AlignedCut.sweep A U := by
  ext y; constructor
  · rintro ⟨r,hr,x,hx,e⟩; rcases hx with hx|hx
    · exact Or.inl ⟨r,hr,x,hx,e⟩
    · exact Or.inr ⟨r,hr,x,hx,e⟩
  · rintro (⟨r,hr,x,hx,e⟩|⟨r,hr,x,hx,e⟩)
    · exact ⟨r,hr,x,Or.inl hx,e⟩
    · exact ⟨r,hr,x,Or.inr hx,e⟩

theorem private_radial_clear_at_small_scales {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    (η : ℝ) (ep : 0<η) :
    ∃ ε ∈ Ioo (0:ℝ) η,
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l))
        (shifted ((1/2:ℝ) • (K.curve b+K.curve r)) ε '' closedArc K r b) := by
  let A := K.curve a
  let M := (1/2:ℝ) • (K.curve b+K.curve r)
  let S := closedArc K a l
  let T := closedArc K r b
  let H := Homeomorph.subRight A
  have commute (ε : ℝ) (y : Space) : shifted (M-A) ε (H y) = shifted M ε y - A := by
    change shifted (M-A) ε (y-A) = _; unfold shifted; module
  by_contra missing
  apply noHexagon
  apply trexagon_of_private_cut_hits cut
  apply extraction_of_displaced_hits cut.order.1 cut.order.2.2.1
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp
    (disjoint_near_shift (compact_source_loop K a l).isClosed
      (compact_source_loop K r b) cut.disjointLoops M)
  refine ⟨min δ η,lt_min dp ep,?_⟩
  intro ε he
  have d := he.2.trans_le (min_le_left ..)
  have e := he.2.trans_le (min_le_right ..)
  have apart := near (show ε∈ball (0:ℝ) δ by simpa [Real.dist_eq,abs_of_pos he.1] using! d)
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨_,⟨y,hy,rfl⟩,eq⟩
    change shifted (M-A) ε (H y) = H x at eq
    rw [commute] at eq
    exact Set.disjoint_left.mp apart hx ⟨y,hy,sub_left_inj.mp eq⟩
  · have hit : ¬Disjoint (AlignedCut.sweep A S) (shifted M ε '' T) :=
      fun clear => missing ⟨ε,⟨he.1,e⟩,clear⟩
    obtain ⟨_,⟨u,hu,x,hx,rfl⟩,y,hy,eq⟩ := Set.not_disjoint_iff.mp hit
    refine ⟨u,hu,H x,mem_image_of_mem _ hx,H y,mem_image_of_mem _ hy,?_⟩
    rw [commute,eq]; change u • (x-A) = _; module

theorem protected_radial_clear_at_small_scales {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    {B C : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C)
    (η : ℝ) (ep : 0<η) :
    ∃ ε ∈ Ioo (0:ℝ) η,
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l ∪ B))
        (shifted ((1/2:ℝ) • (K.curve b+K.curve r)) ε '' (closedArc K r b ∪ C)) := by
  let M := (1/2:ℝ) • (K.curve b+K.curve r)
  have lim := (disjoint_near_shift (compact_sweep _ bC).isClosed
      ((compact_source_loop K r b).union cC) early M).and
    (disjoint_near_shift (compact_sweep _ (compact_source_loop K a l)).isClosed cC late M)
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp lim
  obtain ⟨ε,he,clear⟩ := private_radial_clear_at_small_scales cut noHexagon (min δ η) (lt_min dp ep)
  obtain ⟨bd,ne⟩ := near (show ε∈ball (0:ℝ) δ by
    simpa [Real.dist_eq,abs_of_pos he.1] using! he.2.trans_le (min_le_left ..))
  refine ⟨ε,⟨he.1,he.2.trans_le (min_le_right ..)⟩,?_⟩
  rw [sweep_union]
  apply disjoint_union_left.mpr
  refine ⟨?_,bd⟩
  rw [image_union]; exact disjoint_union_right.mpr ⟨clear,ne⟩

end
end Trefoil.OneHole.Extraction
