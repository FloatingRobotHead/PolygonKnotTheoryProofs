import TrexagonCompat
import AlignedRemoteSourceArcs
import PhysicalWallClearance
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Module

namespace Trefoil.PhysicalWall
open Set Filter Metric
open scoped Topology RealInnerProductSpace

theorem remote_sector_margin (K : AnalyticKnot) {a t cut lo hi p : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exp : Exposed K a)
    (order : Aligned (source K a t) (axis K a t))
    (before : lo < cut) (after : cut < hi) (al : a ≤ lo) (htop : hi ≤ t)
    (hp : p ∈ Ioo (0:ℝ) 1) (hit : K.curve cut-K.curve t=p • axis K a t) :
    ∃ ε>0, ∀ᶠ b in 𝓝 t,
      Disjoint (cthickening ε (segment ℝ (K.curve t) (K.curve cut))) (K.curve '' Icc a lo) ∧
      Disjoint (AlignedCut.sweep (K.curve b) (K.curve '' Icc hi b))
        (cthickening ε (segment ℝ (K.curve a) (K.curve cut))) := by
  have inj : InjOn K.curve (Icc a t) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with less|same|more
    · exact (distinct_in_turn K ha hx.1 less (hy.2.trans_lt ht.2) eq.symm).elim
    · exact same
    · exact (distinct_in_turn K ha hy.1 more (hx.2.trans_lt ht.2) eq).elim
  obtain ⟨n,_,support⟩ := exp
  let H := (innerSL ℝ n).toLinearMap
  have hd : 0 < H (K.curve a-K.curve t) := by
    change 0 < ⟪n,K.curve a-K.curve t⟫
    rw [inner_sub_right]; linarith [support t (Cap.distinct_anchor K ha ht)]
  have supporting (s : ℝ) (_ : s ∈ Icc a t) :
      H (K.curve s-K.curve t) ≤ H (K.curve a-K.curve t) := by
    change ⟪n,K.curve s-K.curve t⟫ ≤ ⟪n,K.curve a-K.curve t⟫
    rw [inner_sub_right,inner_sub_right]
    by_cases eq : K.curve s=K.curve a
    · rw [eq]
    · exact sub_le_sub_right (support _ eq).le _
  obtain ⟨ε,ep,margins⟩ := AlignedCut.remote_source_arcs (K.analytic.contDiff (n:=1)).continuous
    ht.1 inj before after al htop H hd supporting order hp hit
  let T := K.curve t
  let d := axis K a t
  have tag : K.curve cut = p • d + T := sub_eq_iff_eq_add.mp hit
  have enter {A B : Space} {U : Set Space} (side : ∀ x ∈ segment ℝ A B, x-T ∈ U)
      {y : Space} (hy : y ∈ cthickening ε (segment ℝ A B)) : y-T ∈ cthickening ε U := by
    have compact : IsCompact (segment ℝ A B) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    rw [compact.cthickening_eq_biUnion_closedBall ep.le] at hy
    obtain ⟨x,hx,dist⟩ := mem_iUnion₂.mp hy
    apply mem_cthickening_of_dist_le _ (x-T) ε _ (side x hx)
    simpa only [dist_sub_right] using! dist
  have late (x) (hx : x ∈ segment ℝ (K.curve t) (K.curve cut)) :
      x-T ∈ axisPart d 0 p := by
    rw [segment_eq_image] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    refine ⟨v*p,⟨mul_nonneg hv.1 hp.1.le,by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) hp.1.le]⟩,?_⟩
    rw [tag]; change (v*p) • d=(1-v) • T+v • (p • d+T)-T; module
  have early (x) (hx : x ∈ segment ℝ (K.curve a) (K.curve cut)) :
      x-T ∈ axisPart d p 1 := by
    rw [segment_eq_image] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    refine ⟨1-v+v*p,⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hp.2.le)]
    · nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hp.2.le)]
    · have aTag : K.curve a=d+T := by dsimp [d,T,axis]; abel
      rw [tag,aTag]; module
  refine ⟨ε,ep,?_⟩
  filter_upwards [margins] with b hb
  constructor
  · apply disjoint_left.mpr
    rintro _ h ⟨s,hs,rfl⟩
    exact disjoint_left.mp hb.1 (enter late h) ⟨s,hs,rfl⟩
  · apply disjoint_left.mpr
    rintro _ ⟨v,hv,_,⟨s,hs,rfl⟩,rfl⟩ h
    apply disjoint_right.mp hb.2 (enter early h)
    exact ⟨v,hv,K.curve s-T,⟨s,hs,rfl⟩,by dsimp [T]; module⟩

end Trefoil.PhysicalWall
