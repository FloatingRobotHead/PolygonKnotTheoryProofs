import TrexagonCompat
import Trefoil.Ambient
import Trefoil.Clearance

namespace Trefoil
open Set Filter Metric
open scoped Topology NNReal ENNReal

theorem radial_split {S T : Set Space} (hS : IsCompact S) (hT : IsClosed T)
    (clear : Disjoint (radial S) T) {ε : ℝ} (pos : 0 < ε) :
    ∃ U ⊆ ball (0 : Space) ε, AmbientIsotopicFixing T (S ∪ T) (U ∪ T) := by
  classical
  let R := radial S
  have hR : IsCompact R := radial_compact hS
  obtain ⟨δ, δpos, gap⟩ := Metric.exists_pos_forall_lt_edist hR hT clear
  have δreal : 0 < (δ : ℝ) := δpos
  have lower (x) (hx : x∈R) (y) (hy : y∈T) : (δ:ℝ) ≤ dist x y := by
    have H := gap x hx y hy
    rw [edist_nndist, ENNReal.coe_lt_coe] at H
    exact (show (δ:ℝ) < dist x y from H).le
  have outside (x) (hx : x∈T) : x ∉ R := fun hr => Set.disjoint_left.mp clear hr hx
  obtain ⟨M, bound⟩ := hR.isBounded.exists_norm_le
  let C : ℝ≥0 := ⟨max 1 (M/δ), le_trans zero_le_one (le_max_left ..)⟩
  let restricted (x : Space) : Space := if x∈R then x else 0
  have lip : LipschitzOnWith C restricted (R∪T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have one : (1 : ℝ) ≤ C := le_max_left ..
    have estimate (v) (hv : v∈R) (w) (hw : w∈T) : ‖v‖ ≤ (C:ℝ)*dist v w :=
      (bound v hv).trans (calc
        M = (M/δ)*δ := (div_mul_cancel₀ _ δreal.ne').symm
        _ ≤ (C:ℝ)*δ := mul_le_mul_of_nonneg_right (le_max_right ..) δreal.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (lower v hv w hw) C.property)
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · simpa [restricted, hx, hy] using! mul_le_mul_of_nonneg_right one (dist_nonneg (x:=x) (y:=y))
    · simpa [restricted, hx, outside _ hy, dist_zero_right] using! estimate x hx y hy
    · simpa [restricted, hy, outside _ hx, dist_zero_left, dist_comm] using! estimate y hy x hx
    · simpa [restricted, outside _ hx, outside _ hy] using! mul_nonneg C.property (dist_nonneg (x:=x) (y:=y))
  let E := WithLp.equiv 2 (Fin 3 → ℝ)
  have leE : LipschitzWith 1 (E : Space → (Fin 3 → ℝ)) := PiLp.lipschitzWith_ofLp _ _
  obtain ⟨g, lg, eqg⟩ := (leE.comp_lipschitzOnWith lip).extend_pi
  let I := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have leI : LipschitzWith I (E.symm : (Fin 3 → ℝ) → Space) :=
    fun x y => by
      have H := (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin 3 => ℝ)) (E.symm x) (E.symm y)
      simpa [E, I] using! H
  let D (x : Space) : Space := E.symm (g x)
  have ld : LipschitzWith (I * (1*C)) D := leI.comp lg
  have same (x) (hx : x∈R∪T) : D x = restricted x := by
    dsimp [D]
    rw [← eqg hx, Function.comp_apply, E.symm_apply_apply]
  let L := I * (1*C)
  let step : ℝ≥0 := (2 * (L+1))⁻¹
  have sp : 0 < step := by dsimp [step]; positivity
  have realStep : (step:ℝ) = (2 * ((L:ℝ) + 1))⁻¹ := by norm_cast
  have denom : 0 < 2 * ((L:ℝ) + 1) := by positivity
  have smallReal : (step:ℝ) * (L:ℝ) < 1 := by
    rw [realStep, inv_mul_eq_div, div_lt_iff₀ denom]
    linarith [L.property]
  have small : step * L < 1 := smallReal
  have s1 : (step:ℝ) < 1 := by
    rw [realStep, inv_lt_one_iff₀]
    right
    have nonneg : (0 : ℝ) ≤ (L : ℝ) := L.property
    linarith
  let k : ℝ := 1-step
  have kp : 0 < k := sub_pos.mpr s1
  have kl : k < 1 := sub_lt_self _ sp
  let move (x : Space) := x + (-(step:ℝ)) • D x
  have movement (x) (hx : x∈R) : move x = k • x := by
    rw [show move x = x + (-(step:ℝ)) • D x from rfl, same x (Or.inl hx)]
    simp [restricted, hx, k, sub_smul, sub_eq_add_neg, add_smul]
  have fixed (x) (hx : x∈T) : move x = x := by
    rw [show move x = x + (-(step:ℝ)) • D x from rfl, same x (Or.inr hx)]
    simp [restricted, outside _ hx]
  have lipStep : LipschitzWith (step * L) (fun x => (-(step:ℝ)) • D x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ←smul_sub, norm_smul, norm_neg, Real.norm_eq_abs]
    have stepNonneg : (0 : ℝ) ≤ (step : ℝ) := step.property
    rw [abs_of_nonneg stepNonneg]
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using! ld.dist_le_mul x y) step.property
  let scaled (n : ℕ) := (fun x : Space => (k^n) • x) '' S
  have inRadial (n : ℕ) : scaled n ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(k^n,x), ⟨⟨pow_nonneg kp.le _, pow_le_one₀ kp.le kl.le⟩,hx⟩, rfl⟩
  have base : scaled 0 = S := by simp [scaled]
  have advance (n : ℕ) : move '' (scaled n ∪ T) = scaled (n+1) ∪ T := by
    rw [image_union]
    congr 1
    · rw [←image_comp]
      apply image_congr
      intro x hx
      rw [Function.comp_apply, movement _ (inRadial n ⟨x,hx,rfl⟩), smul_smul, pow_succ']
    · simpa using! (image_congr (g := id) fixed)
  have zeroOnT (x : Space) (hx : x ∈ T) : (-(step:ℝ)) • D x = 0 := by
    rw [same x (Or.inr hx)]
    simp [restricted, outside _ hx]
  have iso (n : ℕ) : AmbientIsotopicFixing T (S∪T) (scaled n∪T) := by
    induction n with
    | zero => rw [base]; exact AmbientIsotopicFixing.refl _ _
    | succ n ih =>
      exact ih.trans (advance n ▸ small_displacement_fixing small lipStep (scaled n∪T) T zeroOnT)
  have convergence : Tendsto (fun n : ℕ => k^n * max M 1) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one kp.le kl).mul_const (max M 1)
  obtain ⟨n, hn⟩ := (convergence.eventually_lt_const pos).exists
  refine ⟨scaled n, ?_, iso n⟩
  rintro _ ⟨x, hx, rfl⟩
  have xx : x ∈ R := ⟨(1,x), ⟨by simp,hx⟩,by simp⟩
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg kp.le _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((bound _ xx).trans (le_max_left ..))
    (pow_nonneg kp.le _)) hn

theorem radial_split_separating_ball {S T : Set Space} (hS : IsCompact S) (hT : IsClosed T)
    (nonempty : S.Nonempty) (clear : Disjoint (radial S) T) :
    ∃ ε > 0, ∃ U ⊆ ball (0 : Space) ε,
      Disjoint (closedBall (0 : Space) ε) T ∧
      AmbientIsotopicFixing T (S ∪ T) (U ∪ T) := by
  obtain ⟨x, hx⟩ := nonempty
  have zeroMem : (0 : Space) ∈ radial S := ⟨(0,x), ⟨by simp, hx⟩, by simp⟩
  have out : (0 : Space) ∈ Tᶜ := fun hz => Set.disjoint_left.mp clear zeroMem hz
  obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp (hT.isOpen_compl.mem_nhds out)
  have rp : 0 < r/2 := by positivity
  obtain ⟨U, hU, iso⟩ := radial_split hS hT clear rp
  refine ⟨r/2, rp, U, hU, Set.disjoint_left.mpr ?_, iso⟩
  intro y hy ht
  have yd : dist y 0 ≤ r/2 := hy
  exact inside (show y ∈ ball 0 r from lt_of_le_of_lt yd (by linarith)) ht

theorem protected_radial_split {S T B C S' T' : Set Space}
    (moving : S' ⊆ S ∪ B) (stationary : T' ⊆ T ∪ C)
    (clear : Disjoint (radial S) T)
    (movingClear : Disjoint (radial B) (T ∪ C))
    (stationaryClear : Disjoint (radial S) C)
    (hs : IsCompact S') (ht : IsClosed T') (nonempty : S'.Nonempty) :
    ∃ ε > 0, ∃ U ⊆ ball (0 : Space) ε,
      Disjoint (closedBall (0 : Space) ε) T' ∧
      AmbientIsotopicFixing T' (S' ∪ T') (U ∪ T') := by
  apply radial_split_separating_ball hs ht nonempty
  have M : radial S' ⊆ radial S ∪ radial B := by
    rintro _ ⟨⟨r,x⟩, ⟨hr,hx⟩, rfl⟩
    rcases moving hx with xs|xb
    · exact Or.inl ⟨(r,x), ⟨hr,xs⟩, rfl⟩
    · exact Or.inr ⟨(r,x), ⟨hr,xb⟩, rfl⟩
  exact (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨clear, stationaryClear⟩, movingClear⟩).mono M stationary

end Trefoil
