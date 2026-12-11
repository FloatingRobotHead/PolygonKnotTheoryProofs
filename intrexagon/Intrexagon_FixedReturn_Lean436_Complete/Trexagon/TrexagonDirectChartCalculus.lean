import TrexagonCompat
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Trefoil.DirectCalculus
open Set Filter
open scoped Topology
noncomputable section

theorem projected_parameters (x y source frac : ℝ → ℝ) {i t : ℝ}
    (cx : ∀ s, AnalyticAt ℝ x s) (cy : ∀ s, AnalyticAt ℝ y s)
    (xi : x i ≠ 0) (xt : x t ≠ 0) (yi : y i=0) (yt : y t=0)
    (dy : HasDerivAt y 1 i) (us : Tendsto source (𝓝 t) (𝓝 i))
    (eqs : ∀ᶠ s in 𝓝 t, x (source s) = frac s*x s ∧ y (source s) = frac s*y s)
    (positive : ∀ᶠ s in 𝓝 t, 0<frac s) :
    DifferentiableAt ℝ source t ∧ DifferentiableAt ℝ frac t := by
  let ray (s : ℝ) := y s / x s
  have ri : ray i = 0 := by simp [ray,yi]
  have rt : ray t = 0 := by simp [ray,yt]
  have analytic (s : ℝ) (nz : x s ≠ 0) : AnalyticAt ℝ ray s := (cy s).div (cx s) nz
  have dr : deriv ray i ≠ 0 := by
    rw [show deriv ray i = _ from (dy.div (cx i).differentiableAt.hasDerivAt xi).deriv]
    simp [yi,xi]
  have strict := ((analytic i xi).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)
  let inv := strict.localInverse ray (deriv ray i) i dr
  have leftInv : ∀ᶠ u in 𝓝 i, inv (ray u)=u :=
    (strict.hasStrictFDerivAt_equiv dr).eventually_left_inverse
  have dinv : DifferentiableAt ℝ inv (ray t) := by
    rw [rt,←ri]
    exact (strict.to_localInverse dr).hasDerivAt.differentiableAt
  have sameSource : source =ᶠ[𝓝 t] (fun s => inv (ray s)) := by
    filter_upwards [eqs,positive,us.eventually leftInv] with s eq pos left
    have same : ray (source s)=ray s := by
      dsimp only [ray]
      rw [eq.1,eq.2]
      exact mul_div_mul_left (y s) (x s) pos.ne'
    exact left.symm.trans (congrArg inv same)
  have du : DifferentiableAt ℝ source t :=
    ((dinv.comp t (analytic t xt).differentiableAt).hasDerivAt.congr_of_eventuallyEq sameSource).differentiableAt
  have sameFraction : frac =ᶠ[𝓝 t] (fun s => x (source s)/x s) := by
    filter_upwards [eqs,(cx t).continuousAt.eventually_ne xt] with s eq den
    exact (eq_div_iff den).mpr eq.1.symm
  have df := ((cx (source t)).differentiableAt.comp t du).div (cx t).differentiableAt xt
  exact ⟨du,(df.hasDerivAt.congr_of_eventuallyEq sameFraction).differentiableAt⟩

theorem measured_height (h source frac stored : ℝ → ℝ) {i t p ld ν : ℝ}
    (du : DifferentiableAt ℝ source t) (df : DifferentiableAt ℝ frac t)
    (ut : source t=i) (ft : frac t=p) (zero : h t=0)
    (di : HasDerivAt h 0 i) (dt : HasDerivAt h (ld*(1-p)) t)
    (eqs : (fun s => ν*stored s) =ᶠ[𝓝 t] (fun s => frac s*h s-h (source s))) :
    HasDerivAt (fun s => ν*stored s) (p*ld*(1-p)) t := by
  have atSource : HasDerivAt h 0 (source t) := ut.symm ▸ di
  have expr := (df.hasDerivAt.mul dt).sub (atSource.comp t du.hasDerivAt)
  apply HasDerivAt.congr_of_eventuallyEq _ eqs
  convert! expr using 1
  rw [zero,ft]
  ring

theorem signed_frozen_amplitude {τ ν H ρ : ℝ} (rp : 0<ρ)
    (side : 0 < τ*(ν*H)) :
    (0 < (if 0 < -H then ρ else -ρ)*ν ↔ τ<0) ∧
    ((if 0 < -H then ρ else -ρ)*ν < 0 ↔ 0<τ) := by
  rcases mul_pos_iff.mp side with ⟨tpos,prod⟩|⟨tneg,prod⟩
  · rcases mul_pos_iff.mp prod with ⟨npos,hpos⟩|⟨nneg,hneg⟩
    · rw [if_neg (by linarith : ¬0 < -H)]
      have result := mul_neg_of_neg_of_pos (neg_lt_zero.mpr rp) npos
      exact ⟨iff_of_false (not_lt.mpr result.le) (not_lt.mpr tpos.le), iff_of_true result tpos⟩
    · rw [if_pos (neg_pos.mpr hneg)]
      have result := mul_neg_of_pos_of_neg rp nneg
      exact ⟨iff_of_false (not_lt.mpr result.le) (not_lt.mpr tpos.le), iff_of_true result tpos⟩
  · rcases mul_neg_iff.mp prod with ⟨npos,hneg⟩|⟨nneg,hpos⟩
    · rw [if_pos (neg_pos.mpr hneg)]
      have result := mul_pos rp npos
      exact ⟨iff_of_true result tneg, iff_of_false (not_lt.mpr result.le) (not_lt.mpr tneg.le)⟩
    · rw [if_neg (by linarith : ¬0 < -H)]
      have result := mul_pos_of_neg_of_neg (neg_lt_zero.mpr rp) nneg
      exact ⟨iff_of_true result tneg, iff_of_false (not_lt.mpr result.le) (not_lt.mpr tneg.le)⟩

end
end Trefoil.DirectCalculus
