import TrexagonCompat
import Trefoil.TangleMotion

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

theorem regularized_height_sign
    (z : ℝ → ℝ) {b C D : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (jet : Tendsto (fun s => z s / s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ Y Z δ : ℝ,
      |Y| ≤ C*s^2 → |Z| ≤ D*Y^2 → 0 ≤ δ → 0 < s * (z s + δ*s - Z) := by
  let M := D*C^2+1
  have hM : 0 < M := by dsimp [M]; positivity
  have nearJet := (tendsto_order.mp jet).1 (b/2) (half_lt_self hb)
  have nearZero : ∀ᶠ s in 𝓝[≠] (0:ℝ), |s| < (b/2)/M :=
    nhdsWithin_le_nhds (by simpa [Metric.ball,Real.dist_eq] using!
      (Metric.ball_mem_nhds (0:ℝ) (div_pos (half_pos hb) hM)))
  filter_upwards [nearJet, nearZero, self_mem_nhdsWithin] with s hj hs nonzero
  have sn : s ≠ 0 := nonzero
  intro Y Z δ ybound zbound δpos
  have y2 : Y^2 ≤ C^2*s^4 := by
    calc Y^2 = |Y|^2 := (sq_abs Y).symm
         _ ≤ (C*s^2)^2 := pow_le_pow_left₀ (abs_nonneg _) ybound 2
         _ = _ := by ring
  have z4 : |Z| ≤ D*C^2 * |s|^4 := by
    calc |Z| ≤ D*Y^2 := zbound
         _ ≤ D*(C^2*s^4) := mul_le_mul_of_nonneg_left y2 hD
         _ = D*C^2 * |s|^4 := by rw [show |s|^4=s^4 by simpa using! (Even.pow_abs (by decide : Even 4) s)]; ring
  have small : |s| *(D*C^2) < b/2 := by
    have h := (lt_div_iff₀ hM).mp hs
    dsimp [M] at h
    nlinarith [abs_nonneg s]
  have zsmall : |Z / s^3| < b/2 := by
    rw [abs_div, abs_pow, div_lt_iff₀ (pow_pos (abs_pos.mpr sn) 3)]
    calc |Z| ≤ _ := z4
         _ = (|s| *(D*C^2))*|s|^3 := by ring
         _ < _ := mul_lt_mul_of_pos_right small (pow_pos (abs_pos.mpr sn) 3)
  have order : Z / s^3 < z s / s^3 := (le_abs_self _).trans_lt (zsmall.trans hj)
  have pos : 0 < (z s - Z)/s^3 := by rw [sub_div]; linarith
  have fd : s*(z s - Z) = ((z s - Z)/s^3)*s^4 := by field_simp <;> ring
  have p : 0 < s*(z s - Z) := fd ▸ mul_pos pos (by positivity)
  nlinarith [mul_nonneg δpos (sq_nonneg s)]

theorem straighten_height_graph (p P : C(Time,ℂ)) (fixed : Set Time)
    (inside : ∀ z, ‖p z‖ < 1 ∧ ‖P z‖ < 1)
    (same : ∀ z ∈ fixed, p z = P z) :
    ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
      (∀ v, (H v).1 = v.1) ∧
      (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
      (∀ z, H ((1,z),p z) = ((1,z),P z)) ∧
      (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
      (∀ z ∈ fixed, ∀ t x, H ((t,z),x) = ((t,z),x)) := by
  let m (z : Time) := max ‖p z‖ ‖P z‖
  have cm : Continuous m := p.continuous.norm.max P.continuous.norm
  obtain ⟨z₀,_,best⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Time).Nonempty) cm.continuousOn
  have mlt : m z₀ < 1 := max_lt (inside _).1 (inside _).2
  have mpos : 0 ≤ m z₀ := (norm_nonneg _).trans (le_max_left ..)
  let R := (m z₀+1)/2
  have Rgt : m z₀ < R := by dsimp [R]; linarith
  have Rlt : R < 1 := by dsimp [R]; linarith
  let A : C(Time × Time,ℂ) :=
    ⟨fun v => (1-(v.1:ℝ)) • p v.2 + (v.1:ℝ) • P v.2, by fun_prop⟩
  let B : C(Time × Time,ℂ) := ContinuousMap.const _ (R:ℂ)
  have bound (v : Time × Time) : ‖A v‖ ≤ m z₀ := by
    have maxle : m v.2 ≤ m z₀ := best (mem_univ _)
    calc ‖A v‖ ≤ _ := norm_add_le _ _
         _ = (1-(v.1:ℝ))*‖p v.2‖ + (v.1:ℝ)*‖P v.2‖ := by
           rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
             abs_of_nonneg (sub_nonneg.mpr v.1.2.2),abs_of_nonneg v.1.2.1]
         _ ≤ (1-(v.1:ℝ))*m z₀ + (v.1:ℝ)*m z₀ := by
           exact add_le_add (mul_le_mul_of_nonneg_left ((le_max_left ..).trans maxle) (sub_nonneg.mpr v.1.2.2))
             (mul_le_mul_of_nonneg_left ((le_max_right ..).trans maxle) v.1.2.1)
         _ = _ := by ring
  have bnorm (v) : ‖B v‖ = R := by
    change ‖(R:ℂ)‖ = R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mpos.trans Rgt.le)]
  obtain ⟨H,level,start,mark,rim,face⟩ := Tangle.extend_two_strands A B
    (fun v => ⟨(bound v).trans_lt mlt,(bnorm v).trans_lt Rlt⟩)
    (fun v eq => (not_lt_of_ge (bound v)) (by rw [eq,bnorm]; exact Rgt))
  refine ⟨H,level,start,fun z => ?_,rim,?_⟩
  · simpa [A] using! (mark 1 z).1
  · intro z hz
    apply face z
    intro t
    refine ⟨?_,rfl⟩
    simp [A,same z hz,←add_smul] <;> ring
end Trefoil.MovingFocus
