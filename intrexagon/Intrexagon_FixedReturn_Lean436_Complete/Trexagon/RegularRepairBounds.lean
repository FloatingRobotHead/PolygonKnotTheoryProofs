import TrexagonCompat
import RegularUniformBumps
import RegularPulledEstimates

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section
namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

theorem repair_small_window {a t p ρ : ℝ} (B : LateralGraphBox K i)
    (anchor : K.curve a=0) (terminal : LateralHit K t 1 p) (ρpos : 0<ρ) :
    ∃ δ>0, ∀ l∈Ioo (t-δ) t, ∀ r∈Ioo t (t+δ),
      0<B.front l ∧ B.R<B.front l ∧
      (∀ u : Time, ‖(⟨K.curve ((1-u.val)*l+u.val*r) 1,
        K.curve ((1-u.val)*l+u.val*r) 2⟩ : ℂ)‖≤1) ∧
      ∀ k ε ζ : ℝ, 0≤ζ → |k*ε|<ρ →
        ∀ v : Time × Time, ‖B.bumpedReturnMovie l r k ε ζ v‖<ρ/2 := by
  have at0 := terminal.germ.self_of_nhds
  have y0 : K.curve t 1=0 := by simpa using! at0.1
  have z0 : K.curve t 2=0 := by simpa using! at0.2
  have front : B.front t=1 := by simp [front,terminal.level,y0]
  have normCont : ContinuousAt (fun s => ‖normalProjection (K.curve s)‖) t :=
    (normalProjection.continuous.continuousAt.comp (K.analytic t trivial).continuousAt).norm
  have normSmall : ∀ᶠ s in 𝓝 t, ‖normalProjection (K.curve s)‖<1 :=
    normCont.eventually_lt_const (by
      change ‖normalProjection (K.curve t)‖<1
      rw [normalProjection_apply,y0,z0]
      change ‖(0:ℂ)‖<1
      simp)
  have frontPositive : ∀ᶠ s in 𝓝 t, max (0:ℝ) B.R<B.front s :=
    continuousAt_const.eventually_lt B.continuous_front.continuousAt (by
      rw [front]
      exact max_lt zero_lt_one B.upper)
  obtain ⟨δ,δpos,good⟩ := Metric.mem_nhds_iff.mp
    ((B.return_uniform_small anchor terminal (show 0<ρ/4 from div_pos ρpos (by norm_num))).and
      (normSmall.and frontPositive))
  refine ⟨δ,δpos,?_⟩
  intro l hl r hr
  have nearby (u : Time) : (1-u.val)*l+u.val*r∈ball t δ := by
    have bounds : l≤(1-u.val)*l+u.val*r ∧ (1-u.val)*l+u.val*r≤r := by
      constructor <;> nlinarith [u.property.1,u.property.2,hl.2,hr.1]
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [bounds.1,bounds.2,hl.1,hr.2]
  refine ⟨?_,?_,fun u => (good (nearby u)).2.1.le,?_⟩
  · have h := (le_max_left (0:ℝ) B.R).trans_lt (good (nearby 0)).2.2
    simpa using! h
  · have h := (le_max_right (0:ℝ) B.R).trans_lt (good (nearby 0)).2.2
    simpa using! h
  · intro k ε ζ ζnonneg amplitude v
    have raw := (good (nearby v.1)).1 v.2
    have bump := bump_norm_le k ε ζnonneg v
    change ‖B.returnMovie l r v+
      (k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) • Complex.I‖<ρ/2
    apply (norm_add_le _ _).trans_lt
    change ‖B.returnMovie l r v‖<ρ/4 at raw
    linarith

end LateralGraphBox
end
end Trefoil.Cone
