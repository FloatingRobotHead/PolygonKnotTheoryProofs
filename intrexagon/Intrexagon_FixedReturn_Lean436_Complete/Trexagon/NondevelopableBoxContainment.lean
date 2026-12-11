import TrexagonCompat
import NondevelopableComparisonSpatial
import NondevelopableComparisonPersistence

set_option maxHeartbeats 800000

namespace Trefoil.Nondevelopable
open Set Filter Metric
open scoped Topology
noncomputable section

namespace RulingFrame
open private coord_axes from RulingWallFrame
variable {K : AnalyticKnot} {a t : ℝ} (F : RulingFrame K a t)

noncomputable def shrinkingComparisonBox (m p l d : ℝ) (v : ℝ × ℝ) (w : ℝ × ℂ) : Space :=
  F.coordinatesEquiv.symm ![p+v.1*(2*w.1-1)-m*(v.2*(w.2.re/l)),
    v.2*(w.2.re/l),v.2*(w.2.im/d)+p*(v.2*(w.2.re/l))]+K.curve a

theorem shrinkingComparisonBox_continuous (m p l d : ℝ) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℂ) =>
      F.shrinkingComparisonBox m p l d z.1 z.2) := by
  unfold shrinkingComparisonBox
  apply Continuous.add _ continuous_const
  apply F.coordinatesEquiv.symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : (ℝ × ℝ) × (ℝ × ℂ) =>
      p+z.1.1*(2*z.2.1-1)-m*(z.1.2*(z.2.2.re/l)))
    fun_prop
  · change Continuous (fun z : (ℝ × ℝ) × (ℝ × ℂ) => z.1.2*(z.2.2.re/l))
    fun_prop
  · change Continuous (fun z : (ℝ × ℝ) × (ℝ × ℂ) =>
      z.1.2*(z.2.2.im/d)+p*(z.1.2*(z.2.2.re/l)))
    fun_prop

theorem shrinkingComparisonBox_zero (m p l d : ℝ) (w : ℝ × ℂ) :
    F.shrinkingComparisonBox m p l d (0,0) w =
      edge (K.curve a) (K.curve t) p := by
  have axis : F.coordinatesEquiv.symm ![p,0,0]=p • (K.curve t-K.curve a) := by
    apply F.coordinatesEquiv.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    rw [coordinatesEquiv_apply,map_smul]
    have h := coord_axes F i 0
    fin_cases i <;> simpa using! (congrArg (fun x : ℝ => p*x) h).symm
  simp only [shrinkingComparisonBox,zero_mul,mul_zero,add_zero,sub_zero,axis]
  unfold edge
  module

theorem comparisonChart_eq_shrinking (m p r S l d : ℝ)
    (rn : r≠0) (sn : S≠0) (ln : l≠0) (dn : d≠0) (w : ℝ × ℂ) :
    (F.comparisonChart m p r (S*l) (S*d) rn (mul_ne_zero sn ln)
      (mul_ne_zero sn dn)).symm w =
        F.shrinkingComparisonBox m p l d (r,S⁻¹) w := by
  rw [comparisonChart_symm_apply]
  unfold shrinkingComparisonBox
  congr 2
  funext i
  fin_cases i <;> simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]

theorem comparisonChart_room (m p l d : ℝ) (ln : l≠0) (dn : d≠0)
    {W : Set Space} (openW : IsOpen W)
    (center : edge (K.curve a) (K.curve t) p∈W) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ (r S : ℝ) (rn : r≠0) (sn : S≠0),
      |r|<ρ → |S⁻¹|<ρ →
      (F.comparisonChart m p r (S*l) (S*d) rn (mul_ne_zero sn ln)
        (mul_ne_zero sn dn)).symm ''
          (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) ⊆ W := by
  letI : CompactSpace ↥(closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  let f : (ℝ × ℝ) × (Time × ↥(closedBall (0:ℂ) 1)) → Space := fun z =>
    F.shrinkingComparisonBox m p l d z.1 (z.2.1.val,z.2.2.val)
  have cont : Continuous f := by
    dsimp only [f,shrinkingComparisonBox]
    apply Continuous.add _ continuous_const
    apply F.coordinatesEquiv.symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : (ℝ × ℝ) × (Time × ↥(closedBall (0:ℂ) 1)) =>
        p+z.1.1*(2*z.2.1.val-1)-m*(z.1.2*(z.2.2.val.re/l)))
      fun_prop
    · change Continuous (fun z : (ℝ × ℝ) × (Time × ↥(closedBall (0:ℂ) 1)) =>
        z.1.2*(z.2.2.val.re/l))
      fun_prop
    · change Continuous (fun z : (ℝ × ℝ) × (Time × ↥(closedBall (0:ℂ) 1)) =>
        z.1.2*(z.2.2.val.im/d)+p*(z.1.2*(z.2.2.val.re/l)))
      fun_prop
  have near : ∀ᶠ v : ℝ × ℝ in 𝓝 (0,0),
      ∀ x : Time × ↥(closedBall (0:ℂ) 1), f (v,x)∈W :=
    compact_open_condition f cont openW (fun x => by
      change F.shrinkingComparisonBox m p l d (0,0) _∈W
      rw [shrinkingComparisonBox_zero]
      exact center)
  obtain ⟨ρ,pos,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ρ,pos,?_⟩
  intro r S rn sn small narrow z hz
  obtain ⟨w,hw,rfl⟩ := hz
  rw [comparisonChart_eq_shrinking F m p r S l d rn sn ln dn]
  apply ball (show (r,S⁻¹)∈Metric.ball (0,0) ρ from ?_) (⟨w.1,hw.1⟩,⟨w.2,hw.2⟩)
  simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    using! And.intro small narrow

end RulingFrame
end
end Trefoil.Nondevelopable
