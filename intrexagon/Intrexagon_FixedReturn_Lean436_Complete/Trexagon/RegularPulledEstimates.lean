import TrexagonCompat
import RegularPulledReturn

namespace Trefoil.Cone
open Set Metric
open scoped Topology NNReal
noncomputable section
namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

private theorem projection_displacement (N : Space →L[ℝ] ℂ) (F : Space → Space) (x : Space) :
    ‖N (F x)‖≤‖N x‖+‖N‖*‖F x-x‖ := by
  calc
    ‖N (F x)‖ = ‖N x+N (F x-x)‖ := by rw [←map_add]; congr 2; abel
    _ ≤ ‖N x‖+‖N (F x-x)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (N.le_opNorm _) _

theorem source_normal_margin (B : LateralGraphBox K i) {ρ : ℝ}
    (inside : ∀ z, ‖B.sourceGraph z‖<ρ) :
    ∃ m>0, ∀ s∈Icc B.l B.r, ‖normalProjection (K.curve s)‖+m≤ρ := by
  obtain ⟨z,_,largest⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set Time).Nonempty)
    B.sourceGraph.continuous.norm.continuousOn
  refine ⟨ρ-‖B.sourceGraph z‖,sub_pos.mpr (inside z),?_⟩
  intro s hs
  obtain ⟨w,hw⟩ := B.source.surjective ⟨s,hs⟩
  have bound := largest (mem_univ w)
  change ‖B.sourceGraph w‖≤‖B.sourceGraph z‖ at bound
  have same : B.sourceGraph w=normalProjection (K.curve s) := by
    change (⟨K.curve (B.source w) 1,K.curve (B.source w) 2⟩ : ℂ)=_
    rw [hw]
    rfl
  rw [same] at bound
  linarith

theorem inverse_small_graph_conditions (B : LateralGraphBox K i) {ρ ζ : ℝ}
    (ρpos : 0<ρ) (ζpos : 0<ζ) (inside : ∀ z, ‖B.sourceGraph z‖<ρ) :
    ∃ η>0, ∀ (l r k ε : ℝ) (H : Time → Space ≃ₜ Space) (W : Set Space) (c : ℝ≥0),
      (c:ℝ)<η →
      (∀ u, LipschitzOnWith c (fun y => (H u).symm y-y) W) →
      (∀ u y, y∈W → ‖(H u).symm y-y‖<η) →
      K.curve '' Icc B.l B.r⊆W →
      (∀ v : Time × Time, B.repairPoint l r k ε ζ v∈W) →
      (∀ u : Time, ‖(⟨K.curve ((1-u.val)*l+u.val*r) 1,
        K.curve ((1-u.val)*l+u.val*r) 2⟩ : ℂ)‖≤1) →
      |k*ε|≤1 →
      (∀ v : Time × Time, ‖B.bumpedReturnMovie l r k ε ζ v‖≤ρ/2) →
      (∀ u, StrictMonoOn (fun s => B.observation ((H u).symm (K.curve s))) (Icc B.l B.r)) ∧
      (∀ u, StrictMonoOn (fun z => B.observation ((H u).symm
        (B.repairedSpatial l r k ε ζ u z))) (Icc (0:ℝ) 1)) ∧
      (∀ v : Time × Time,
        |B.observation ((H v.1).symm (B.repairPoint l r k ε ζ v))-
        B.observation (B.repairPoint l r k ε ζ v)| < (B.R-B.L)*ζ/4) ∧
      (∀ u s, s∈Icc B.l B.r → ‖normalProjection ((H u).symm (K.curve s))‖<ρ) ∧
      (∀ v : Time × Time, ‖normalProjection ((H v.1).symm (B.repairPoint l r k ε ζ v))‖<ρ) := by
  obtain ⟨sTol,sTolPos,sourceStable⟩ := B.source_graph_stability
  obtain ⟨m,mPos,margin⟩ := B.source_normal_margin inside
  let C : ℝ≥0 := ‖slabInverseLinear B.shear B.L B.R‖₊ *
    max 1 (Real.toNNReal (|B.R-B.L| * 2+1))
  let D := ‖B.observation‖*(C:ℝ)
  let η := min sTol (min ((B.R-B.L)/(D+1))
    (min ((B.R-B.L)*ζ/(4*(‖B.observation‖+1)))
      (min (m/(‖normalProjection‖+1)) (ρ/(2*(‖normalProjection‖+1))))))
  have Dnonneg : 0≤D := mul_nonneg (norm_nonneg _) C.coe_nonneg
  have ηpos : 0<η := lt_min sTolPos (lt_min
    (div_pos (sub_pos.mpr B.gap) (by linarith)) (lt_min
      (div_pos (mul_pos (sub_pos.mpr B.gap) ζpos) (by positivity)) (lt_min
        (div_pos mPos (by positivity)) (div_pos ρpos (by positivity)))))
  have ηs : η≤sTol := min_le_left ..
  have ηr : η≤(B.R-B.L)/(D+1) := (min_le_right ..).trans (min_le_left ..)
  have ηo : η≤(B.R-B.L)*ζ/(4*(‖B.observation‖+1)) :=
    ((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)
  have ηn : η≤m/(‖normalProjection‖+1) :=
    (((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have ηq : η≤ρ/(2*(‖normalProjection‖+1)) :=
    (((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨η,ηpos,?_⟩
  intro l r k ε H W c cSmall lip near sourceW returnW terminalBound amplitude normalBound
  have sourceMono (u : Time) := sourceStable (H u).symm c (cSmall.trans_le ηs) ((lip u).mono sourceW)
  have qConstant : (‖slabInverseLinear B.shear B.L B.R‖₊ *
      max 1 (Real.toNNReal (|B.R-B.L| * (1:ℝ)/(1/2)+|k*ε|/4)) : ℝ≥0)≤C := by
    apply mul_le_mul_right
    apply max_le_max le_rfl
    apply Real.toNNReal_mono
    nlinarith [amplitude,abs_nonneg (B.R-B.L)]
  have returnMono (u : Time) : StrictMonoOn (fun z => B.observation ((H u).symm
      (B.repairedSpatial l r k ε ζ u z))) (Icc (0:ℝ) 1) := by
    apply B.repairedSpatial_stability l r k ε ζ u (M:=1) (by simpa using! terminalBound u)
      (H u).symm _ ((lip u).mono ?_)
    · have rate := (lt_div_iff₀ (show 0<D+1 by linarith)).mp (cSmall.trans_le ηr)
      have bound : (‖slabInverseLinear B.shear B.L B.R‖₊ *
          max 1 (Real.toNNReal (|B.R-B.L| * (1:ℝ)/(1/2)+|k*ε|/4)) : ℝ)≤C := by
        exact_mod_cast qConstant
      have mult := mul_le_mul_of_nonneg_left bound (mul_nonneg (norm_nonneg B.observation) c.coe_nonneg)
      dsimp [D] at rate
      norm_num only [NNReal.coe_one,NNReal.coe_mul]
      nlinarith [c.coe_nonneg]
    · rintro y ⟨z,hz,rfl⟩
      exact returnW (u,⟨z,hz⟩)
  have observe (u : Time) (y : Space) (hy : y∈W) :
      |B.observation ((H u).symm y)-B.observation y|<(B.R-B.L)*ζ/4 := by
    have bound := B.observation.le_opNorm ((H u).symm y-y)
    rw [map_sub,Real.norm_eq_abs] at bound
    have nearY := near u y hy
    have threshold := (le_div_iff₀ (by positivity : 0<4*(‖B.observation‖+1))).mp ηo
    have mult := mul_le_mul_of_nonneg_left nearY.le (norm_nonneg B.observation)
    nlinarith [norm_nonneg B.observation]
  refine ⟨sourceMono,returnMono,fun v => observe v.1 _ (returnW v),?_,?_⟩
  · intro u s hs
    have normBound := projection_displacement normalProjection (H u).symm (K.curve s)
    have small := near u _ (sourceW (mem_image_of_mem _ hs))
    have threshold := (le_div_iff₀ (by positivity : 0<‖normalProjection‖+1)).mp ηn
    have mult := mul_le_mul_of_nonneg_left small.le (norm_nonneg normalProjection)
    have safe := margin s hs
    nlinarith [norm_nonneg normalProjection]
  · intro v
    have normBound := projection_displacement normalProjection (H v.1).symm
      (B.repairPoint l r k ε ζ v)
    have exactNormal : normalProjection (B.repairPoint l r k ε ζ v)=B.bumpedReturnMovie l r k ε ζ v := by
      apply Complex.ext <;> rfl
    rw [exactNormal] at normBound
    have small := near v.1 _ (returnW v)
    have threshold := (le_div_iff₀ (by positivity : 0<2*(‖normalProjection‖+1))).mp ηq
    have mult := mul_le_mul_of_nonneg_left small.le (norm_nonneg normalProjection)
    nlinarith [norm_nonneg normalProjection,normalBound v]

end LateralGraphBox
end
end Trefoil.Cone
