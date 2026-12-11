import TrexagonCompat
import RegularFanCutoff
import RegularFanGeneratorBounds

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

noncomputable def maskedDisplacement (F : Fan) (L R c δ d : ℝ) (x : Space) : Space :=
  F.move x (bend L R c (c+limitWeight (F.scale x) (F.err x) δ*(d-c)) (F.angle x))-x

theorem maskedDisplacement_eq (F : Fan) (L R c δ d : ℝ) (x : Space) :
    maskedDisplacement F L R c δ d x =
      F.scale x • (F.V (F.angle x+(d-c)*fanCutoff F L R c δ x)-F.V (F.angle x)) :=
  masked_displacement_formula F L R c d δ x

theorem SourceFan.masked_displacement_small {K : AnalyticKnot} {a b q L R δ : ℝ}
    (F : SourceFan K a b) (ordinary : deriv F.h b ≠ 0) (qn : q ≠ 0)
    (hc : F.h b ∈ Ioo L R) (δpos : 0 < δ) :
    let x₀ := F.O+q • F.V (F.h b)
    ∃ (radius η : ℝ) (C : ℝ≥0), 0 < radius ∧ 0 < η ∧
      ∀ d : ℝ, |d-F.h b| < η →
        LipschitzOnWith (‖d-F.h b‖₊*C)
          (maskedDisplacement F.toFan L R (F.h b) δ d) (ball x₀ radius) := by
  let c := F.h b
  let x₀ := F.O+q • F.V c
  have interval : c ∈ Icc (F.h F.l) (F.h F.r) := by
    have lr := F.lb.trans F.br
    have mid : b ∈ Icc F.l F.r := ⟨F.lb.le,F.br.le⟩
    exact ⟨F.ordered.monotoneOn (left_mem_Icc.mpr lr.le) mid F.lb.le,
      F.ordered.monotoneOn mid (right_mem_Icc.mpr lr.le) F.br.le⟩
  have ray := F.at_ray qn (F.angular c interval)
  obtain ⟨angleA,scaleA,errorA⟩ := F.central_ray_coordinates_analytic ordinary qn
  obtain ⟨r,D,M,rpos,derivative,derivativeBound,derivativeLip⟩ :=
    F.generator_interval_bounds ordinary
  obtain ⟨rad,Ch,Ck,Ce,radpos,hLip,kLip,eLip⟩ :=
    F.central_ray_coordinates_lipschitz ordinary qn
  let Kb : ℝ≥0 := ‖q‖₊+1
  have angleNear : ∀ᶠ x in 𝓝 x₀, F.angle x ∈ Ioo (c-r/2) (c+r/2) :=
    angleA.continuousAt (isOpen_Ioo.mem_nhds (by
      change F.angle x₀ ∈ _
      rw [ray.1]
      constructor <;> linarith))
  have scaleNear : ∀ᶠ x in 𝓝 x₀, |F.scale x| < (Kb:ℝ) := by
    have initial : ‖F.scale x₀‖ < (Kb:ℝ) := by rw [ray.2.1]; dsimp [Kb]; simp
    simpa only [Real.norm_eq_abs] using! scaleA.continuousAt.norm.eventually_lt_const initial
  obtain ⟨radius,radiuspos,window⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x₀ radpos) (angleNear.and scaleNear))
  let U := ball x₀ radius
  have inclusion : U ⊆ ball x₀ rad := fun x hx => (window hx).1
  have anglePadded (x : Space) (hx : x ∈ U) : |F.angle x-c| < r/2 :=
    abs_lt.mpr ⟨by linarith [(window hx).2.1.1],by linarith [(window hx).2.1.2]⟩
  have base (x : Space) (hx : x ∈ U) : F.angle x ∈ Icc (c-r) (c+r) := by
    constructor <;> linarith [(window hx).2.1.1,(window hx).2.1.2]
  let Cw := ‖δ⁻¹‖₊*(Ck+Ck+Ce) + max ‖(c-L)⁻¹‖₊ ‖(R-c)⁻¹‖₊*Ch
  have wLip : LipschitzOnWith Cw (fanCutoff F.toFan L R c δ) U :=
    fanCutoff_lipschitz F.toFan hc δpos (hLip.mono inclusion) (kLip.mono inclusion)
      (eLip.mono inclusion)
  let C : ℝ≥0 := Kb*(D*Ch+M*Cw)+Ck*M
  refine ⟨radius,r/2,C,radiuspos,half_pos rpos,?_⟩
  intro d hd
  have shifted (x : Space) (hx : x ∈ U) (y : Space) (hy : y ∈ U) :
      F.angle x+(d-c)*fanCutoff F.toFan L R c δ y ∈ Icc (c-r) (c+r) := by
    have weight := fanCutoff_bound F.toFan hc δpos y
    have step : |(d-c)*fanCutoff F.toFan L R c δ y| ≤ |d-c| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) weight
    have all : |(F.angle x-c)+(d-c)*fanCutoff F.toFan L R c δ y| < r :=
      (abs_add_le _ _).trans_lt (by linarith [anglePadded x hx])
    have bounds := abs_lt.mp all
    constructor <;> linarith [bounds.1,bounds.2]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,maskedDisplacement_eq,maskedDisplacement_eq]
  have estimate := scaled_increment_bound derivative derivativeLip derivativeBound
    (hLip.mono inclusion) (kLip.mono inclusion) wLip
    (fun x hx => (window hx).2.2.le)
    (fun x _ => fanCutoff_bound F.toFan hc δpos x) base shifted hy hx
  simpa only [C,NNReal.coe_mul,NNReal.coe_add,coe_nnnorm,Real.norm_eq_abs,dist_comm] using! estimate

end
end Trefoil.Slide
