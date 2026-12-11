import TrexagonCompat
import RegularExplicitBump
import StableSourceGraphs
import RegularParameterizedInverse

namespace Trefoil.Cone
open Set Metric Filter
open scoped Topology NNReal
noncomputable section

namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

theorem source_secant (B : LateralGraphBox K i) (s : ℝ) (hs : s ∈ Icc B.l B.r)
    (t : ℝ) (ht : t ∈ Icc B.l B.r) (st : s < t) :
    (1/2)*(t-s) ≤ B.observation (K.curve t)-B.observation (K.curve s) := by
  have A (u : ℝ) : AnalyticAt ℝ B.front u :=
    (K.coordAt 0 u).add (analyticAt_const.mul (K.coordAt 1 u))
  exact ((convex_Icc ..).mul_sub_lt_image_sub_of_lt_deriv
    B.continuous_front.continuousOn
    (fun u _ => (A u).differentiableAt.differentiableWithinAt)
    (fun u hu => B.forward u (interior_subset hu)) s hs t ht st).le

theorem source_lipschitz (B : LateralGraphBox K i) :
    ∃ C : ℝ≥0, LipschitzOnWith C K.curve (Icc B.l B.r) := by
  have dc : Continuous (deriv K.curve) :=
    continuous_iff_continuousAt.mpr (fun s => (K.analytic s trivial).deriv.continuousAt)
  obtain ⟨M,bound⟩ := isCompact_Icc.bddAbove_image dc.norm.continuousOn
  refine ⟨Real.toNNReal M,(convex_Icc ..).lipschitzOnWith_of_nnnorm_deriv_le
    (fun s _ => (K.analytic s trivial).differentiableAt) ?_⟩
  intro s hs
  apply NNReal.coe_le_coe.mp
  exact (bound (mem_image_of_mem _ hs)).trans (Real.le_coe_toNNReal M)

theorem source_parameter_strictMono (B : LateralGraphBox K i) :
    StrictMono (fun z : Time => (B.source z).val) := by
  intro z w zw
  apply lt_of_not_ge
  intro backwards
  have coord : B.observation (K.curve (B.source z)) <
      B.observation (K.curve (B.source w)) := by
    change K.curve (B.source z) 0+B.shear*K.curve (B.source z) 1 <
      K.curve (B.source w) 0+B.shear*K.curve (B.source w) 1
    rw [B.longitudinal,B.longitudinal]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (show z.val < w.val from zw) (sub_pos.mpr B.gap)) _
  rcases backwards.eq_or_lt with eq|lt
  · change (B.source w).val = (B.source z).val at eq
    rw [eq] at coord
    exact lt_irrefl _ coord
  · have reverse := B.source_secant _ (B.source w).property _ (B.source z).property lt
    linarith

theorem source_graph_stability (B : LateralGraphBox K i) :
    ∃ ε > (0:ℝ), ∀ (F : Space → Space) (c : ℝ≥0), (c:ℝ) < ε →
      LipschitzOnWith c (fun x => F x-x) (K.curve '' Icc B.l B.r) →
      StrictMonoOn (fun s => B.observation (F (K.curve s))) (Icc B.l B.r) := by
  obtain ⟨C,lip⟩ := B.source_lipschitz
  let D := ‖B.observation‖*(C:ℝ)
  have Dnonneg : 0 ≤ D := mul_nonneg (norm_nonneg _) C.coe_nonneg
  refine ⟨(1/2)/(D+1),div_pos (by norm_num) (by linarith),?_⟩
  intro F c small displacement
  have bound := (lt_div_iff₀ (show 0<D+1 by linarith)).mp small
  apply strictMonoOn_of_small_displacement B.observation F lip B.source_secant _ displacement
  dsimp [D] at bound
  nlinarith [c.coe_nonneg]

def repairedSpatial (B : LateralGraphBox K i) (l r k ε ζ : ℝ) (u : Time) (z : ℝ) : Space :=
  B.chart.symm (z,repairedReturn B.L B.R
    (max (B.front ((1-u.val)*l+u.val*r)) (1/2)) k ε ζ u
    (⟨K.curve ((1-u.val)*l+u.val*r) 1,K.curve ((1-u.val)*l+u.val*r) 2⟩ : ℂ) z)

theorem repairedSpatial_exact (B : LateralGraphBox K i) (l r k ε ζ : ℝ)
    (u z : Time) :
    B.repairedSpatial l r k ε ζ u z=B.chart.symm (z.val,B.bumpedReturnMovie l r k ε ζ (u,z)) := rfl

theorem repairedSpatial_coordinate (B : LateralGraphBox K i) (l r k ε ζ : ℝ)
    (u : Time) (z : ℝ) :
    B.observation (B.repairedSpatial l r k ε ζ u z)=B.L+(B.R-B.L)*z := by
  dsimp [repairedSpatial,chart,sourceSlabChart,observation]
  simp

theorem repairedSpatial_lipschitz (B : LateralGraphBox K i) (l r k ε ζ : ℝ)
    (u : Time) {M : ℝ≥0}
    (bound : ‖(⟨K.curve ((1-u.val)*l+u.val*r) 1,
      K.curve ((1-u.val)*l+u.val*r) 2⟩ : ℂ)‖ ≤ M) :
    LipschitzWith (‖slabInverseLinear B.shear B.L B.R‖₊ *
      max 1 (Real.toNNReal (|B.R-B.L| *(M:ℝ)/(1/2)+|k*ε| /4)))
      (B.repairedSpatial l r k ε ζ u) :=
  sourceSlab_graph_lipschitz B.shear B.L B.R B.gap
    (repairedReturn_lipschitz B.L B.R k ε ζ (by norm_num : (0:ℝ)<1/2) M
      (le_max_right ..) u _ bound)

theorem repairedSpatial_stability (B : LateralGraphBox K i) (l r k ε ζ : ℝ)
    (u : Time) {M c : ℝ≥0}
    (bound : ‖(⟨K.curve ((1-u.val)*l+u.val*r) 1,
      K.curve ((1-u.val)*l+u.val*r) 2⟩ : ℂ)‖ ≤ M)
    (F : Space → Space)
    (small : ‖B.observation‖*(c:ℝ)*
      (‖slabInverseLinear B.shear B.L B.R‖₊ *
        max 1 (Real.toNNReal (|B.R-B.L| *(M:ℝ)/(1/2)+|k*ε| /4)) : ℝ≥0) < B.R-B.L)
    (displacement : LipschitzOnWith c (fun x => F x-x)
      (B.repairedSpatial l r k ε ζ u '' Icc (0:ℝ) 1)) :
    StrictMonoOn (fun z => B.observation (F (B.repairedSpatial l r k ε ζ u z)))
      (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_small_displacement B.observation F
    (B.repairedSpatial_lipschitz l r k ε ζ u bound).lipschitzOnWith _ small displacement
  intro s hs t ht st
  rw [B.repairedSpatial_coordinate,B.repairedSpatial_coordinate]
  linarith

end LateralGraphBox
end
end Trefoil.Cone
