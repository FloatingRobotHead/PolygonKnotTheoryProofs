import Intrexagon.FixedReturn.ChordCollisions

/-!
# Analytic fractions for the projected moving-chord crossing

The fixed return AF and the left chord endpoint C do not move.  Coordinates
in the frame consisting of the velocity at D, the chord CD, and the return
AF give explicit analytic functions for both crossing fractions and the
signed transverse separation.
-/

namespace Trefoil.FixedReturn

open Set Filter
open scoped Topology

noncomputable section

/-- Explicit analytic projected-crossing fractions through a prescribed
proper chord-return collision.  The uniqueness assertion concerns all real
fractions, not only fractions already known to lie in the segment interiors. -/
theorem analytic_projected_crossing_of_fractions
    {K : AnalyticKnot} {a c f d₀ u₀ v₀ : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d₀ ∧ d₀ < f ∧ f < a + 1)
    (hu : u₀ ∈ Ioo (0 : ℝ) 1) (hv : v₀ ∈ Ioo (0 : ℝ) 1)
    (cross : edge (K.curve c) (K.curve d₀) u₀ =
      edge (K.curve a) (K.curve f) v₀) :
    ∃ lam mu separation : ℝ → ℝ,
      AnalyticAt ℝ lam d₀ ∧ AnalyticAt ℝ mu d₀ ∧ AnalyticAt ℝ separation d₀ ∧
      lam d₀ = u₀ ∧ mu d₀ = v₀ ∧ separation d₀ = 0 ∧
      ∀ᶠ s in 𝓝 d₀,
        lam s ∈ Ioo (0 : ℝ) 1 ∧ mu s ∈ Ioo (0 : ℝ) 1 ∧
        edge (K.curve c) (K.curve s) (lam s) -
          edge (K.curve a) (K.curve f) (mu s) =
            separation s • deriv K.curve d₀ ∧
        chordHeight G c lam s = separation s * G.normal (deriv K.curve d₀) ∧
        ∀ l m z : ℝ,
          edge (K.curve c) (K.curve s) l - edge (K.curve a) (K.curve f) m =
            z • deriv K.curve d₀ →
          l = lam s ∧ m = mu s ∧ z = separation s := by
  let A := K.curve a
  let C := K.curve c
  let F := K.curve f
  let V := deriv K.curve d₀
  let U := K.curve d₀ - C
  let W := F - A
  have hit : ChordReturnCollision K a c f d₀ := ⟨u₀, hu, v₀, hv, cross⟩
  have trans := hit.transverse_moving_endpoint hc order
  let axes : Fin 3 → Space := ![V, U, W]
  let M := basisOfLinearIndependentOfCardEqFinrank trans
    (by simp : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (M : Fin 3 → Space) = axes :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (M.coord i)
  have coeff (i j : Fin 3) : N i (axes j) = if j = i then 1 else 0 := by
    rw [← bv]
    simp [N, Module.Basis.coord_apply, Finsupp.single_apply]
  have decomp (x : Space) : N 0 x • V + N 1 x • U + N 2 x • W = x := by
    have h := M.sum_repr x
    rw [Fin.sum_univ_three] at h
    change N 0 x • M 0 + N 1 x • M 1 + N 2 x • M 2 = x at h
    simpa only [congrFun bv 0, congrFun bv 1, congrFun bv 2] using! h
  let X (s : ℝ) := K.curve s - C
  let g (i : Fin 3) (s : ℝ) := N i (X s)
  have atBase (i : Fin 3) : g i d₀ = if (1 : Fin 3) = i then 1 else 0 := by
    simpa [g, X, axes, U] using! coeff i 1
  have one : g 1 d₀ = 1 := by simp [atBase]
  have zero₂ : g 2 d₀ = 0 := by norm_num [atBase]
  have zero₀ : g 0 d₀ = 0 := by norm_num [atBase]
  have analytic (i : Fin 3) : AnalyticAt ℝ (g i) d₀ :=
    ((N i).analyticAt _).comp ((K.analytic d₀ trivial).sub analyticAt_const)
  let lam (s : ℝ) := u₀ / g 1 s
  let mu (s : ℝ) := v₀ + lam s * g 2 s
  let separation (s : ℝ) := lam s * g 0 s
  have nz₀ : g 1 d₀ ≠ 0 := one.trans_ne one_ne_zero
  have al : AnalyticAt ℝ lam d₀ := analyticAt_const.div (analytic 1) nz₀
  have am : AnalyticAt ℝ mu d₀ := analyticAt_const.add (al.mul (analytic 2))
  have az : AnalyticAt ℝ separation d₀ := al.mul (analytic 0)
  have lv : lam d₀ = u₀ := by simp [lam, one]
  have mv : mu d₀ = v₀ := by simp [mu, zero₂]
  have zv : separation d₀ = 0 := by simp [separation, zero₀]
  have base : A - C = u₀ • U - v₀ • W := by
    calc
      _ = edge A F v₀ - C - v₀ • W := by unfold edge W; module
      _ = _ := by
        rw [show edge A F v₀ = edge C (K.curve d₀) u₀ from cross.symm]
        unfold edge U
        module
  have expr (s l m : ℝ) : edge C (K.curve s) l - edge A F m =
      l • X s - (u₀ • U + (m - v₀) • W) := by
    calc
      _ = l • X s - ((A - C) + m • W) := by unfold edge X W; module
      _ = _ := by rw [base]; module
  have returnHeight (m : ℝ) : G.normal (edge (K.curve a) (K.curve f) m) = G.level := by
    simp only [edge, map_add, map_smul, smul_eq_mul, G.left_hit, G.right_hit]
    ring
  refine ⟨lam, mu, separation, al, am, az, lv, mv, zv, ?_⟩
  filter_upwards [al.continuousAt.eventually (isOpen_Ioo.mem_nhds (lv ▸ hu)),
    am.continuousAt.eventually (isOpen_Ioo.mem_nhds (mv ▸ hv)),
    (analytic 1).continuousAt.eventually_ne nz₀] with s ls ms nz
  have lu : lam s * g 1 s = u₀ := div_mul_cancel₀ _ nz
  have equation : edge C (K.curve s) (lam s) - edge A F (mu s) = separation s • V := by
    rw [expr]
    conv_lhs => lhs; rhs; rw [← decomp (X s)]
    change lam s • (g 0 s • V + g 1 s • U + g 2 s • W) -
      (u₀ • U + (mu s - v₀) • W) = separation s • V
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, lu]
    dsimp [mu, separation]
    module
  have heightEquation : chordHeight G c lam s = separation s * G.normal V := by
    have h := congrArg G.normal equation
    rw [map_sub, map_smul] at h
    change G.normal (edge (K.curve c) (K.curve s) (lam s)) -
      G.normal (edge (K.curve a) (K.curve f) (mu s)) = separation s * G.normal V at h
    rw [returnHeight] at h
    exact h
  refine ⟨ls, ms, equation, heightEquation, ?_⟩
  intro l m z eq
  rw [expr] at eq
  have obs (i : Fin 3) := congrArg (N i) eq
  have obs' (i : Fin 3) :
      l * g i s - (u₀ * (if (1 : Fin 3) = i then 1 else 0) +
        (m - v₀) * (if (2 : Fin 3) = i then 1 else 0)) =
          z * (if (0 : Fin 3) = i then 1 else 0) := by
    have h := obs i
    rw [map_sub, map_smul, map_add, map_smul, map_smul, map_smul] at h
    change l * g i s - (u₀ * N i (axes 1) + (m - v₀) * N i (axes 2)) =
      z * N i (axes 0) at h
    simpa only [coeff] using! h
  have h₁ := obs' 1
  have h₂ := obs' 2
  have h₀ := obs' 0
  norm_num at h₁ h₂ h₀
  have el : l = lam s := (eq_div_iff nz).mpr (by linarith)
  refine ⟨el, ?_, ?_⟩
  · dsimp [mu]
    rw [← el]
    linarith
  · dsimp [separation]
    rw [← el]
    linarith

/-- Every properly ordered collision supplies actual analytic fractions,
with a positive interior fraction at the collision. -/
theorem ChordReturnCollision.analytic_projected_crossing
    {K : AnalyticKnot} {a c f d₀ : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d₀ ∧ d₀ < f ∧ f < a + 1)
    (hit : ChordReturnCollision K a c f d₀) :
    ∃ lam mu separation : ℝ → ℝ,
      AnalyticAt ℝ lam d₀ ∧ AnalyticAt ℝ mu d₀ ∧ AnalyticAt ℝ separation d₀ ∧
      lam d₀ ∈ Ioo (0 : ℝ) 1 ∧ mu d₀ ∈ Ioo (0 : ℝ) 1 ∧ separation d₀ = 0 ∧
      ∀ᶠ s in 𝓝 d₀,
        lam s ∈ Ioo (0 : ℝ) 1 ∧ mu s ∈ Ioo (0 : ℝ) 1 ∧
        edge (K.curve c) (K.curve s) (lam s) -
          edge (K.curve a) (K.curve f) (mu s) =
            separation s • deriv K.curve d₀ ∧
        chordHeight G c lam s = separation s * G.normal (deriv K.curve d₀) ∧
        ∀ l m z : ℝ,
          edge (K.curve c) (K.curve s) l - edge (K.curve a) (K.curve f) m =
            z • deriv K.curve d₀ →
          l = lam s ∧ m = mu s ∧ z = separation s := by
  obtain ⟨u₀, hu, v₀, hv, cross⟩ := hit
  obtain ⟨lam, mu, separation, al, am, az, lv, mv, zv, near⟩ :=
    analytic_projected_crossing_of_fractions G hc order hu hv cross
  exact ⟨lam, mu, separation, al, am, az, lv ▸ hu, mv ▸ hv, zv, near⟩

end
end Trefoil.FixedReturn
