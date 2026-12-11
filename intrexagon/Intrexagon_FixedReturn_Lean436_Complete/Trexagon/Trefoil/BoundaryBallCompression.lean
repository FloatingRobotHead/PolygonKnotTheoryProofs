import TrexagonCompat
import SplitBandMarkedContraction

namespace Trefoil.SplitBand
open Set Filter Metric
open scoped Topology NNReal
open private displacement displacement_lip displacement_eq rate rate_continuous rate_nonneg rate_lt_one
  weight from SplitBandMarkedContraction
noncomputable section

theorem controlled_radial_compression {K T : Set Space} (hc : IsCompact K) (conv : Convex ℝ K)
    (at0 : (0 : Space)∈K) (tc : IsClosed T) (tn : T.Nonempty) (apart : Disjoint K T)
    {ε : ℝ} (ep : 0<ε) :
    ∃ H : Space ≃ₜ Space, MapsTo H K (ball 0 ε) ∧ (∀ x∈T, H x=x) ∧ ∀ x, ‖H x‖≤‖x‖ := by
  obtain ⟨G,_,_,move⟩ := small_displacement_motion
    (show (3/4:ℝ≥0)<1 by exact_mod_cast (show (3/4:ℝ)<1 by norm_num)) (displacement_lip T)
  let g := G 1
  let k (x : Space) := 1-rate T x
  have form (x : Space) : g x=k x • x := by
    rw [show g x=x+(1:Time).val • displacement T x from move 1 x,displacement_eq]
    change x+(1:ℝ) • (-rate T x • x)=(1-rate T x) • x
    module
  have kk (x) : k x∈Icc (0:ℝ) 1 := ⟨(sub_pos.mpr (rate_lt_one T x)).le,
    sub_le_self _ (rate_nonneg T x)⟩
  have scale (x) : ‖g x‖=k x*‖x‖ := by rw [form,norm_smul,Real.norm_of_nonneg (kk x).1]
  obtain ⟨p,hp,minRate⟩ := hc.exists_isMinOn ⟨0,at0⟩ (rate_continuous T).continuousOn
  have positive : 0<rate T p := by
    have dd := (tc.notMem_iff_infDist_pos tn).mp (fun h => disjoint_left.mp apart hp h)
    have wt : 0<weight T p := lt_min dd zero_lt_one
    unfold rate
    exact div_pos (mul_pos (by norm_num) wt) (by positivity)
  let q := k p
  have q1 : q<1 := sub_lt_self _ positive
  obtain ⟨M,bound⟩ := hc.isBounded.exists_norm_le
  have limit : Tendsto (fun n : ℕ => q^n*M) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one (kk p).1 q1).mul_const M
  obtain ⟨n,small⟩ := (limit.eventually_lt_const ep).exists
  let H (n : ℕ) : Space ≃ₜ Space := Nat.rec (Homeomorph.refl Space) (fun _ e => e.trans g) n
  have shrink (n : ℕ) (x : Space) (hx : x∈K) : H n x∈K ∧ ‖H n x‖≤q^n*‖x‖ := by
    induction n with
    | zero => simpa [H] using! hx
    | succ n ih =>
      change g (H n x)∈K ∧ ‖g (H n x)‖≤_
      refine ⟨form _ ▸ conv.smul_mem_of_zero_mem at0 ih.1 (kk _),?_⟩
      rw [scale,pow_succ',mul_assoc]
      exact mul_le_mul (sub_le_sub_left (minRate ih.1) _) ih.2 (norm_nonneg _) (kk p).1
  refine ⟨H n,fun x hx => mem_ball_zero_iff.mpr (((shrink n x hx).2.trans
    (mul_le_mul_of_nonneg_left (bound x hx) (pow_nonneg (kk p).1 n))).trans_lt small),?_,?_⟩
  · intro x hx
    clear small
    induction n with
    | zero => rfl
    | succ n ih =>
      change g (H n x)=x
      rw [show H n x=x from ih,form]
      simp [k,rate,weight,infDist_zero_of_mem hx]
  · intro x
    have all (j : ℕ) : ‖H j x‖≤‖x‖ := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        change ‖g (H j x)‖≤_
        rw [scale]
        exact (mul_le_of_le_one_left (norm_nonneg _) (kk _).2).trans ih
    exact all n

theorem shrink_ball_to_mark {b : Space} {r R ε : ℝ} (mark : ‖b‖=r) (gap : r<R) (ep : 0<ε) :
    ∃ G : Space ≃ₜ Space, (∀ x, ‖x‖≤r → dist (G x) b<ε) ∧
      (∀ x, R≤‖x‖ → G x=x) ∧ ∀ x, dist (G x) b≤dist x b := by
  let A := Homeomorph.subRight b
  let K := closedBall (-b) r
  let T := (ball (-b) R)ᶜ
  have distance (x : Space) : dist (A x) (-b)=‖x‖ := by
    change dist (x-b) (-b)=_
    rw [dist_eq_norm]; simp
  have at0 : (0:Space)∈K := by simp [K,mark]
  have opp : T.Nonempty := by
    obtain ⟨v,hv⟩ := exists_norm_eq (E:=Space) (show 0≤R by linarith [norm_nonneg b])
    exact ⟨A v,fun h => (distance v ▸ (mem_ball.mp h)).ne hv⟩
  obtain ⟨H,tiny,fix,near⟩ := controlled_radial_compression (K:=K) (T:=T) (isCompact_closedBall ..)
    (convex_closedBall ..) at0 isOpen_ball.isClosed_compl opp
    (disjoint_left.mpr (fun x hx off => off (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt gap)))) ep
  let G := A.trans (H.trans A.symm)
  have len (x : Space) : dist (G x) b=‖H (A x)‖ := by change dist (H (A x)+b) b=_; simp [dist_eq_norm]
  refine ⟨G,fun x hx => len x ▸ mem_ball_zero_iff.mp (tiny (mem_closedBall.mpr ((distance x).symm ▸ hx))),
    ?_,fun x => len x ▸ near (A x)⟩
  intro x hx
  have out : A x∈T := fun inside => (not_lt_of_ge hx) ((distance x) ▸ mem_ball.mp inside)
  change A.symm (H (A x))=x
  rw [fix _ out,A.symm_apply_apply]

end
end Trefoil.SplitBand
