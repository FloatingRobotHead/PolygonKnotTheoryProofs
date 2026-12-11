import TrexagonCompat
import Trefoil.BoundaryBallCompression

namespace TrexagonTransfer
open Set Filter Metric Topology Trefoil Trefoil.SplitBand
open scoped Topology NNReal
open private displacement displacement_lip displacement_eq rate rate_continuous rate_nonneg rate_lt_one
  weight from SplitBandMarkedContraction
noncomputable section

theorem compress_with_fixed_attachment {K T : Set Space} (compact : IsCompact K)
    (radial : ∀ x∈K, ∀ t∈Icc (0:ℝ) 1, t • x∈K) (closed : IsClosed T) (tn : T.Nonempty)
    (touch : ∀ x∈K, x∈T → x=0) {ε : ℝ} (ep : 0<ε) :
    ∃ H : Space ≃ₜ Space, MapsTo H K (ball 0 ε) ∧ EqOn H id T := by
  let E := K ∩ (ball (0:Space) (ε/2))ᶜ
  rcases E.eq_empty_or_nonempty with empty|nonempty
  · refine ⟨Homeomorph.refl _,?_,fun _ _ => rfl⟩
    intro x hx
    apply ball_subset_ball (show ε/2≤ε by linarith)
    by_contra off
    exact (show E.Nonempty from ⟨x,hx,off⟩).ne_empty empty
  have ec : IsCompact E := compact.inter_right isOpen_ball.isClosed_compl
  obtain ⟨p,hp,minRate⟩ := ec.exists_isMinOn nonempty (rate_continuous T).continuousOn
  have off : p∉T := fun ht => hp.2 (touch p hp.1 ht ▸ mem_ball_self (half_pos ep))
  have positive : 0<rate T p := by
    have dd := (closed.notMem_iff_infDist_pos tn).mp off
    have wt : 0<weight T p := lt_min dd zero_lt_one
    unfold rate; exact div_pos (mul_pos (by norm_num) wt) (by positivity)
  obtain ⟨G,_,_,move⟩ := small_displacement_motion
    (show (3/4:ℝ≥0)<1 by exact_mod_cast (show (3/4:ℝ)<1 by norm_num)) (displacement_lip T)
  let k (x : Space) := 1-rate T x
  let q := k p
  have kk (x) : k x∈Icc (0:ℝ) 1 := ⟨(sub_pos.mpr (rate_lt_one T x)).le,sub_le_self _ (rate_nonneg T _)⟩
  have q1 : q<1 := sub_lt_self _ positive
  have form (x : Space) : G 1 x=k x • x := by
    rw [move,displacement_eq]; change x+(1:ℝ) • (-rate T x • x)=(1-rate T x) • x; module
  have scale (x) : ‖G 1 x‖=k x*‖x‖ := by rw [form,norm_smul,Real.norm_of_nonneg (kk _).1]
  have closer (x) : ‖G 1 x‖≤‖x‖ := (scale x).le.trans (mul_le_of_le_one_left (norm_nonneg _) (kk _).2)
  let H (n : ℕ) : Space ≃ₜ Space := Nat.rec (Homeomorph.refl _) (fun _ e => e.trans (G 1)) n
  have inK (n : ℕ) {x} (hx : x∈K) : H n x∈K := by
    induction n with
    | zero => exact hx
    | succ n ih => exact (form _).symm ▸ radial _ ih _ (kk _)
  have below (n : ℕ) (x) (hx : x∈K) (large : ε/2≤‖H n x‖) : ‖H n x‖≤q^n*‖x‖ := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      change ε/2≤‖G 1 (H n x)‖ at large
      have prev := large.trans (closer (H n x))
      have now : H n x∈E := ⟨inK n hx,fun h => (not_lt_of_ge prev) (mem_ball_zero_iff.mp h)⟩
      change ‖G 1 (H n x)‖≤_
      rw [scale,pow_succ',mul_assoc]
      exact mul_le_mul (sub_le_sub_left (minRate now) 1) (ih prev) (norm_nonneg _) (kk _).1
  obtain ⟨M,bound⟩ := compact.isBounded.exists_norm_le
  have limit : Tendsto (fun n : ℕ => q^n*M) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one (kk p).1 q1).mul_const M
  obtain ⟨n,small⟩ := (limit.eventually_lt_const ep).exists
  refine ⟨H n,?_,?_⟩
  · intro x hx
    apply mem_ball_zero_iff.mpr
    rcases lt_or_ge ‖H n x‖ (ε/2) with near|far
    · exact near.trans (half_lt_self ep)
    · exact ((below n x hx far).trans (mul_le_mul_of_nonneg_left (bound x hx) (pow_nonneg (kk p).1 n))).trans_lt small
  · intro x hx
    clear small
    induction n with
    | zero => rfl
    | succ n ih =>
      change G 1 (H n x)=x
      rw [show H n x=x from ih,form]
      simp [k,rate,weight,infDist_zero_of_mem hx]

end
end TrexagonTransfer
