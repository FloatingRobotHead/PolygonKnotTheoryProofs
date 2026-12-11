import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TrexagonCompat
import RegularGraphParameters

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem strictMonoOn_of_small_displacement
    {γ : ℝ → Space} {l r m : ℝ} {C c : ℝ≥0}
    (H : Space →L[ℝ] ℝ) (F : Space → Space)
    (sourceLip : LipschitzOnWith C γ (Icc l r))
    (secant : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      m * (t-s) ≤ H (γ t)-H (γ s))
    (small : ‖H‖ * (c : ℝ) * C < m)
    (displacementLip : LipschitzOnWith c (fun x => F x-x) (γ '' Icc l r)) :
    StrictMonoOn (fun s => H (F (γ s))) (Icc l r) := by
  intro s hs t ht st
  have sourceBound : ‖γ t-γ s‖ ≤ (C : ℝ)*(t-s) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr st)] using!
      sourceLip.dist_le_mul t ht s hs
  have displacementBound : ‖(F (γ t)-γ t)-(F (γ s)-γ s)‖ ≤
      (c : ℝ)*(C : ℝ)*(t-s) := by
    apply (displacementLip.dist_le_mul (γ t) (mem_image_of_mem γ ht)
      (γ s) (mem_image_of_mem γ hs)).trans
    simpa only [dist_eq_norm, mul_assoc] using!
      mul_le_mul_of_nonneg_left sourceBound c.coe_nonneg
  have coordinateBound : |H ((F (γ t)-γ t)-(F (γ s)-γ s))| ≤
      ‖H‖*(c : ℝ)*(C : ℝ)*(t-s) := by
    apply (H.le_opNorm _).trans
    simpa only [mul_assoc] using!
      mul_le_mul_of_nonneg_left displacementBound (norm_nonneg H)
  have lower := (abs_le.mp coordinateBound).1
  simp only [map_sub] at lower
  have strict := mul_lt_mul_of_pos_right small (sub_pos.mpr st)
  linarith [secant s hs t ht st]

theorem parameterization_of_small_displacement
    {γ : ℝ → Space} {l r m : ℝ} {C c : ℝ≥0}
    (lr : l < r) (H : Space →L[ℝ] ℝ) (F : Space → Space)
    (sourceLip : LipschitzOnWith C γ (Icc l r))
    (secant : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      m * (t-s) ≤ H (γ t)-H (γ s))
    (small : ‖H‖ * (c : ℝ) * C < m)
    (displacementLip : LipschitzOnWith c (fun x => F x-x) (γ '' Icc l r)) :
    ∃ parameter : Time ≃ₜ Icc l r,
      (parameter 0).val=l ∧ (parameter 1).val=r ∧
      ∀ z : Time, H (F (γ (parameter z))) =
        H (F (γ l))+(H (F (γ r))-H (F (γ l)))*z.val := by
  have dispCont : ContinuousOn (fun s => F (γ s)-γ s) (Icc l r) :=
    displacementLip.continuousOn.comp sourceLip.continuousOn
      (fun s hs => mem_image_of_mem γ hs)
  have cont : ContinuousOn (fun s => F (γ s)) (Icc l r) := by
    simpa only [Pi.add_def, sub_add_cancel] using! dispCont.add sourceLip.continuousOn
  exact monotone_interval_parameterization _ lr (H.continuous.comp_continuousOn cont)
    (strictMonoOn_of_small_displacement H F sourceLip secant small displacementLip)

theorem stable_actual_source_parameterization (K : AnalyticKnot)
    (H : Space →L[ℝ] ℝ) {i δ : ℝ}
    (forward : 0 < H (deriv K.curve i)) (δpos : 0 < δ) :
    ∃ l r ε : ℝ, 0 < ε ∧
      i-δ < l ∧ l < i ∧ i < r ∧ r < i+δ ∧
      ∀ (F : Space → Space) (c : ℝ≥0), (c : ℝ) < ε →
        LipschitzOnWith c (fun x => F x-x) (K.curve '' Icc l r) →
        StrictMonoOn (fun s => H (F (K.curve s))) (Icc l r) ∧
        ∃ parameter : Time ≃ₜ Icc l r,
          (parameter 0).val=l ∧ (parameter 1).val=r ∧
          ∀ z : Time, H (F (K.curve (parameter z))) =
            H (F (K.curve l))+(H (F (K.curve r))-H (F (K.curve l)))*z.val := by
  let f (s : ℝ) := H (K.curve s)
  let m := H (deriv K.curve i)/2
  have mp : 0 < m := half_pos forward
  have A (s : ℝ) : AnalyticAt ℝ f s :=
    (H.analyticAt _).comp (K.analytic s trivial)
  have di : deriv f i=H (deriv K.curve i) :=
    (H.hasFDerivAt.comp_hasDerivAt i
      (K.analytic i trivial).differentiableAt.hasDerivAt).deriv
  obtain ⟨C,U,hU,sourceLip⟩ :=
    ((K.analytic i trivial).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨ρ,hρ,window⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const.eventually_lt (A i).deriv.continuousAt
      (show m < deriv f i by rw [di]; exact half_lt_self forward)).and hU)
  let radius := min (ρ/2) (δ/2)
  have hp : 0 < radius := lt_min (half_pos hρ) (half_pos δpos)
  have hρr : radius < ρ := (min_le_left ..).trans_lt (half_lt_self hρ)
  have hδr : radius < δ := (min_le_right ..).trans_lt (half_lt_self δpos)
  let l := i-radius
  let r := i+radius
  have lr : l < r := by dsimp [l,r]; linarith
  have inside (s : ℝ) (hs : s ∈ Icc l r) : m < deriv f s ∧ s ∈ U := by
    apply window
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [l,r] at hs
    constructor <;> linarith [hs.1,hs.2]
  have lowerMono : StrictMonoOn (fun s => f s-m*s) (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun s _ => ((A s).continuousAt.sub
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
    intro s hs
    have derivative : HasDerivAt (fun s => f s-m*s) (deriv f s-m) s := by
      simpa using! (A s).differentiableAt.hasDerivAt.sub ((hasDerivAt_id s).const_mul m)
    change 0 < deriv (fun s => f s-m*s) s
    rw [derivative.deriv]
    linarith [(inside s (interior_subset hs)).1]
  have secant (s : ℝ) (hs : s ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc l r)
      (st : s < t) : m*(t-s) ≤ H (K.curve t)-H (K.curve s) := by
    have lower := lowerMono hs ht st
    dsimp [f] at lower
    linarith
  have localLip : LipschitzOnWith C K.curve (Icc l r) :=
    sourceLip.mono (fun s hs => (inside s hs).2)
  let D := ‖H‖*(C : ℝ)
  have Dnonneg : 0 ≤ D := mul_nonneg (norm_nonneg H) C.coe_nonneg
  let ε := m/(D+1)
  have εpos : 0 < ε := div_pos mp (by linarith)
  refine ⟨l,r,ε,εpos,?_,?_,?_,?_,?_⟩
  · dsimp [l]; linarith
  · dsimp [l]; linarith
  · dsimp [r]; linarith
  · dsimp [r]; linarith
  · intro F c hc displacementLip
    have scaled : (c : ℝ)*(D+1) < m :=
      (lt_div_iff₀ (show 0 < D+1 by linarith)).mp hc
    have small : ‖H‖*(c : ℝ)*C < m := by
      dsimp [D] at scaled
      nlinarith [c.coe_nonneg]
    exact ⟨strictMonoOn_of_small_displacement H F localLip secant small displacementLip,
      parameterization_of_small_displacement lr H F localLip secant small displacementLip⟩

end
end Trefoil.Cone
