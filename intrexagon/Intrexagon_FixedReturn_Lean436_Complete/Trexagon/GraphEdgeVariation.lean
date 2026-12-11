import TrexagonCompat
import GraphDisplacementMotion
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Trefoil.GraphMetric
open Set Filter
open scoped Topology NNReal
noncomputable section

theorem uniform_edge_variation {W : Type*} [TopologicalSpace W]
    (f : W → ℝ → Space) (hf : Continuous (fun p : W×ℝ => f p.1 p.2))
    (z : W) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ w in 𝓝 z, ∀ s ∈ Icc (0:ℝ) 1, dist (f w s) (f z s)<ε := by
  let F (w : W) : C(Time,Space) :=
    ⟨fun s => f w s,hf.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have fc : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have near : ∀ᶠ w in 𝓝 z, dist (F w) (F z)<ε :=
    (fc.dist continuous_const).continuousAt.eventually_lt continuousAt_const (by simpa using! ep)
  filter_upwards [near] with w hw
  intro s hs
  exact (ContinuousMap.dist_apply_le_dist (f:=F w) (g:=F z) ⟨s,hs⟩).trans_lt hw

theorem c1_edge_variation {W : Type*} [TopologicalSpace W]
    (f d : W → ℝ → Space)
    (hf : Continuous (fun p : W×ℝ => f p.1 p.2))
    (hd : Continuous (fun p : W×ℝ => d p.1 p.2))
    (der : ∀ w s, HasDerivAt (f w) (d w s) s)
    (z : W) {ε : ℝ≥0} (ep : 0<ε) :
    ∀ᶠ w in 𝓝 z,
      (∀ s ∈ Icc (0:ℝ) 1, dist (f w s) (f z s)<ε) ∧
      LipschitzOnWith ε (fun s => f w s-f z s) (Icc (0:ℝ) 1) := by
  filter_upwards [uniform_edge_variation f hf z ep,uniform_edge_variation d hd z ep]
    with w values slopes
  refine ⟨values,(convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s _ => ((der w s).sub (der z s)).hasDerivWithinAt) ?_⟩
  intro s hs
  exact_mod_cast (show ‖d w s-d z s‖≤(ε:ℝ) from (slopes s hs).le)

def sourceEdge (K : AnalyticKnot) (z : ℝ×ℝ) (s : ℝ) : Space :=
  K.curve (z.1+s*(z.2-z.1))

def sourceEdgeDerivative (K : AnalyticKnot) (z : ℝ×ℝ) (s : ℝ) : Space :=
  (z.2-z.1) • deriv K.curve (z.1+s*(z.2-z.1))

theorem sourceEdge_variation (K : AnalyticKnot) (z : ℝ×ℝ)
    {ε : ℝ≥0} (ep : 0<ε) :
    ∀ᶠ w in 𝓝 z,
      (∀ s ∈ Icc (0:ℝ) 1, dist (sourceEdge K w s) (sourceEdge K z s)<ε) ∧
      LipschitzOnWith ε (fun s => sourceEdge K w s-sourceEdge K z s) (Icc (0:ℝ) 1) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have dk := (K.analytic.contDiff (n:=1)).differentiable (by norm_num)
  have cd := (K.analytic.contDiff (n:=1)).continuous_deriv le_rfl
  apply c1_edge_variation (sourceEdge K) (sourceEdgeDerivative K) _ _ _ z ep
  · dsimp [sourceEdge]; fun_prop
  · dsimp [sourceEdgeDerivative]; fun_prop
  · intro w s
    have param : HasDerivAt (fun v : ℝ => w.1+v*(w.2-w.1)) (w.2-w.1) s := by
      simpa only [one_mul,id_eq] using!
        ((hasDerivAt_id s).mul_const (w.2-w.1)).const_add w.1
    exact (dk _).hasDerivAt.scomp s param

def returnEdge (K : AnalyticKnot) (z : ℝ×ℝ) (s : ℝ) : Space :=
  K.curve z.1+s • (K.curve z.2-K.curve z.1)

theorem returnEdge_eq (K : AnalyticKnot) (z : ℝ×ℝ) (s : ℝ) :
    returnEdge K z s=edge (K.curve z.1) (K.curve z.2) s := by
  dsimp [returnEdge,edge]; module

theorem returnEdge_variation (K : AnalyticKnot) (z : ℝ×ℝ)
    {ε : ℝ≥0} (ep : 0<ε) :
    ∀ᶠ w in 𝓝 z,
      (∀ s ∈ Icc (0:ℝ) 1, dist (returnEdge K w s) (returnEdge K z s)<ε) ∧
      LipschitzOnWith ε (fun s => returnEdge K w s-returnEdge K z s) (Icc (0:ℝ) 1) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  apply c1_edge_variation (returnEdge K)
    (fun w _ => K.curve w.2-K.curve w.1) _ _ _ z ep
  · dsimp [returnEdge]; fun_prop
  · fun_prop
  · intro w s
    change HasDerivAt (fun v : ℝ => K.curve w.1+v • (K.curve w.2-K.curve w.1)) _ s
    simpa only [one_smul,id_eq] using!
      ((hasDerivAt_id s).smul_const (K.curve w.2-K.curve w.1)).const_add (K.curve w.1)

end
end Trefoil.GraphMetric
