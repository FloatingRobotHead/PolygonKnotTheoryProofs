import TrexagonCompat
import GraphMotionExtension
import GraphDisplacementGlue

namespace Trefoil.Handcuff
open Set
open scoped NNReal ENNReal
noncomputable section

private def euclideanFactor : ℝ≥0 :=
  (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal

private theorem from_coordinates_lipschitz :
    LipschitzWith euclideanFactor
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm : (Fin 3 → ℝ) → Space) := by
  intro x y
  have h := (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin 3 => ℝ))
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm y)
  simpa [euclideanFactor] using! h

private theorem clip_displacement {D : Space → Space} {c : ℝ≥0}
    (lip : LipschitzWith c D) {r : ℝ} (rp : 0≤r) :
    ∃ d : Space → Space, LipschitzWith (euclideanFactor*c) d ∧
      (∀ x, ‖d x‖ ≤ (euclideanFactor:ℝ)*r) ∧
      ∀ x, ‖D x‖≤r → d x=D x := by
  let E := WithLp.equiv 2 (Fin 3 → ℝ)
  let p (x : Space) (i : Fin 3) := max (-r) (min r (D x i))
  have scalar (i : Fin 3) : LipschitzWith c (fun x => D x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have coord : dist (D x i) (D y i)≤dist (D x) (D y) := by
      simpa only [dist_eq_norm,PiLp.sub_apply] using! PiLp.norm_apply_le (D x-D y) i
    exact coord.trans (lip.dist_le_mul x y)
  have pl : LipschitzWith c p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg c.property dist_nonneg)).mpr
    intro i
    exact (((scalar i).const_min r).const_max (-r)).dist_le_mul x y
  have pb (x : Space) : ‖p x‖≤r := by
    apply (pi_norm_le_iff_of_nonneg rp).mpr
    intro i
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  let d (x : Space) : Space := E.symm (p x)
  refine ⟨d,from_coordinates_lipschitz.comp pl,?_,?_⟩
  · intro x
    have est := from_coordinates_lipschitz.dist_le_mul (p x) 0
    have z : E.symm 0=(0:Space) := rfl
    simpa only [←dist_zero_right,z] using!
      est.trans (mul_le_mul_of_nonneg_left (by simpa using! pb x) euclideanFactor.property)
  · intro x hx
    have val (i : Fin 3) : p x i=D x i := by
      have h := (PiLp.norm_apply_le (D x) i).trans hx
      rw [Real.norm_eq_abs,abs_le] at h
      dsimp [p]
      rw [min_eq_right h.2,max_eq_right h.1]
    exact congrArg E.symm (funext val)

theorem bounded_graph_displacement_linear_motion {α : Type*} (f : α → Space)
    {η : ℝ} (hp : 0<η) :
    ∃ ε>0, ∃ δ>0, ∀ g : α → Space,
      (∀ p q, dist (g p-f p) (g q-f q) ≤ ε*dist (f p) (f q)) →
      (∀ p, ‖g p-f p‖≤δ) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
        ∀ t p, H t (f p)=f p+(t:ℝ) • (g p-f p) := by
  let L := euclideanFactor*lipschitzExtensionConstant Space
  let ε : ℝ≥0 := (2*(L+1))⁻¹
  let δ := η/((euclideanFactor:ℝ)+1)
  have ep : 0<ε := by dsimp [ε]; positivity
  have dp : 0<δ := div_pos hp (by positivity)
  have small : euclideanFactor*(lipschitzExtensionConstant Space*ε)<1 := by
    rw [←mul_assoc]
    apply NNReal.coe_lt_coe.mp
    change (L:ℝ)*(2*((L:ℝ)+1))⁻¹<1
    rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity : 0<2*((L:ℝ)+1))]
    linarith [show (0:ℝ)≤L from L.property]
  have strict : (euclideanFactor:ℝ)*δ<η := by
    dsimp [δ]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0<(euclideanFactor:ℝ)+1)]
    nlinarith
  refine ⟨ε,ep,δ,dp,?_⟩
  intro g metric bound
  obtain ⟨D,lipD,graph⟩ := extend_graph_displacement f g metric
  obtain ⟨d,lipd,bounded,agree⟩ := clip_displacement lipD dp.le
  have on_graph (p : α) : d (f p)=g p-f p :=
    (agree (f p) (by rw [graph]; exact bound p)).trans (graph p)
  obtain ⟨H,forward,backward,motion⟩ := small_displacement_motion small lipd
  refine ⟨H,forward,backward,?_,?_,?_⟩
  · intro x; simp [motion]
  · intro t x
    rw [motion,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    exact ((mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)).trans
      (by simpa using! bounded x)).trans_lt strict
  · intro t p; rw [motion,on_graph]

theorem bounded_graph_displacement_motion {α : Type*} (f : α → Space)
    {η : ℝ} (hp : 0<η) :
    ∃ ε>0, ∃ δ>0, ∀ g : α → Space,
      (∀ p q, dist (g p-f p) (g q-f q) ≤ ε*dist (f p) (f q)) →
      (∀ p, ‖g p-f p‖≤δ) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
        ∀ p, H 1 (f p)=g p := by
  obtain ⟨ε,ep,δ,dp,construct⟩ := bounded_graph_displacement_linear_motion f hp
  refine ⟨ε,ep,δ,dp,?_⟩
  intro g metric bound
  obtain ⟨H,forward,backward,start,small,move⟩ := construct g metric bound
  exact ⟨H,forward,backward,start,small,fun p => by simpa using! move 1 p⟩

theorem bounded_graph_displacement {α : Type*} (f : α → Space)
    {η : ℝ} (hp : 0<η) :
    ∃ ε>0, ∃ δ>0, ∀ g : α → Space,
      (∀ p q, dist (g p-f p) (g q-f q) ≤ ε*dist (f p) (f q)) →
      (∀ p, ‖g p-f p‖≤δ) →
      ∃ H : Space ≃ₜ Space, (∀ x, dist (H x) x<η) ∧
        ∀ p, H (f p)=g p := by
  obtain ⟨ε,ep,δ,dp,construct⟩ := bounded_graph_displacement_motion f hp
  refine ⟨ε,ep,δ,dp,?_⟩
  intro g metric bound
  obtain ⟨H,_,_,_,small,graph⟩ := construct g metric bound
  exact ⟨H 1,small 1,graph⟩

end
end Trefoil.Handcuff
