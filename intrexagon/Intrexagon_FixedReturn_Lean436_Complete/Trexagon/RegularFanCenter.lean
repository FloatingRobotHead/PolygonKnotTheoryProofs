import TrexagonCompat
import RegularFanUniform

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem maskedDisplacement_center_small (F : Fan) {L R c δ : ℝ}
    (hc : c ∈ Ioo L R) (x : Space) {τ : ℝ} (τpos : 0 < τ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ c₀ d : ℝ, dist c₀ c < σ → dist d c < σ →
      ‖maskedDisplacement F L R c₀ δ d x‖ < τ := by
  have cont : ContinuousAt (fun z : ℝ × ℝ => maskedDisplacement F L R z.1 δ z.2 x) (c,c) := by
    have left : ContinuousAt (fun z : ℝ × ℝ => (F.angle x-L)/(z.1-L)) (c,c) :=
      continuousAt_const.div (continuous_fst.continuousAt.sub continuousAt_const)
        (sub_pos.mpr hc.1).ne'
    have right : ContinuousAt (fun z : ℝ × ℝ => (R-F.angle x)/(R-z.1)) (c,c) :=
      continuousAt_const.div (continuousAt_const.sub continuous_fst.continuousAt)
        (sub_pos.mpr hc.2).ne'
    have minimum : ContinuousAt (fun z : ℝ × ℝ =>
        min ((F.angle x-L)/(z.1-L)) ((R-F.angle x)/(R-z.1))) (c,c) :=
      lipschitzWith_min.continuous.continuousAt.comp (left.prodMk right)
    have tent : ContinuousAt (fun z : ℝ × ℝ => angularTent L R z.1 (F.angle x)) (c,c) :=
      lipschitzWith_max.continuous.continuousAt.comp (continuousAt_const.prodMk minimum)
    have angle : ContinuousAt (fun z : ℝ × ℝ => F.angle x+(z.2-z.1)*
        fanCutoff F L R z.1 δ x) (c,c) := continuousAt_const.add
      ((continuous_snd.continuousAt.sub continuous_fst.continuousAt).mul
        (continuousAt_const.mul tent))
    have generation : ContinuousAt (fun z : ℝ × ℝ =>
        F.V (F.angle x+(z.2-z.1)*fanCutoff F L R z.1 δ x)) (c,c) :=
      F.V.continuous.continuousAt.comp angle
    simp_rw [maskedDisplacement_eq]
    exact (continuousAt_const (y := F.scale x)).smul (generation.sub continuousAt_const)
  have initial : ‖maskedDisplacement F L R c δ c x‖ < τ := by
    simpa [maskedDisplacement,bend,Fan.move] using! τpos
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (c,c),
      ‖maskedDisplacement F L R z.1 δ z.2 x‖ < τ := cont.norm.eventually_lt_const initial
  obtain ⟨σ,positive,window⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨σ,positive,?_⟩
  intro c₀ d hc₀ hd
  apply window (y := (c₀,d))
  change max (dist c₀ c) (dist d c) < σ
  exact max_lt hc₀ hd

end
end Trefoil.Slide
