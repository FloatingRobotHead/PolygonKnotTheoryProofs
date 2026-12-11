import TrexagonCompat
import MarkedChordSlide

namespace Trefoil.Tangle
open Set Metric Filter
open scoped Topology
noncomputable section

theorem nearby_chord_feet (A : Space) {B : ℝ → Space} {b l r : ℝ}
    (cB : ContinuousAt B b) (ab : A≠B b) (hl : 0<l) (lr : l<r) (hr : r<1)
    {L R : ℝ → ℝ} (cL : ContinuousAt L b) (cR : ContinuousAt R b) (Lb : L b=l) (Rb : R b=r)
    {W : Set Space} (ow : IsOpen W) (wl : edge A (B b) l ∈ W) (wr : edge A (B b) r ∈ W) :
    ∀ᶠ s in 𝓝 b, ∃ (H : Time → Space ≃ₜ Space) (f : ℝ → ℝ),
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∉W → H t x=x) ∧
      f 0=0 ∧ f 1=1 ∧ f l=L s ∧ f r=R s ∧
      (∀ u, H 1 (edge A (B s) u)=edge A (B s) (f u)) ∧
      ∀ u v, u≤v → H 1 '' (edge A (B s) '' Icc u v)=edge A (B s) '' Icc (f u) (f v) := by
  obtain ⟨d,dp,dl⟩ := Metric.isOpen_iff.mp ow _ wl
  obtain ⟨e,ep,er⟩ := Metric.isOpen_iff.mp ow _ wr
  let m := min d e
  have mp : 0<m := lt_min dp ep
  let N := ‖B b-A‖+1
  have Np : 0<N := by dsimp [N]; positivity
  let h := min (min l (1-r)) (min ((r-l)/3) (m/(4*N)))
  have hp : 0<h := lt_min (lt_min hl (sub_pos.mpr hr))
    (lt_min (div_pos (sub_pos.mpr lr) (by norm_num)) (div_pos mp (by positivity)))
  have hlh : h ≤ l := (min_le_left ..).trans (min_le_left ..)
  have hrh : h ≤ 1-r := (min_le_left ..).trans (min_le_right ..)
  have gap : h ≤ (r-l)/3 := (min_le_right ..).trans (min_le_left ..)
  have hN : h*(4*N) ≤ m := (le_div_iff₀ (by positivity : 0<4*N)).mp
    ((min_le_right ..).trans (min_le_right ..))
  have Bne : ∀ᶠ s in 𝓝 b, B s≠A := cB.eventually_ne ab.symm
  have nearN : ∀ᶠ s in 𝓝 b, ‖B s-A‖ < N := (cB.sub continuousAt_const).norm.eventually_lt_const
    (by change ‖B b-A‖<‖B b-A‖+1; linarith)
  have cen (u : ℝ) : ContinuousAt (fun s => edge A (B s) u) b := by
    unfold edge; fun_prop
  have near (u : ℝ) : ∀ᶠ s in 𝓝 b, dist (edge A (B s) u) (edge A (B b) u)<m/2 :=
    (cen u).eventually (Metric.ball_mem_nhds _ (half_pos mp))
  have nL : ∀ᶠ s in 𝓝 b, |L s-l|<h/2 :=
    (cL.sub continuousAt_const).abs.eventually_lt_const (by simp [Lb,half_pos hp])
  have nR : ∀ᶠ s in 𝓝 b, |R s-r|<h/2 :=
    (cR.sub continuousAt_const).abs.eventually_lt_const (by simp [Rb,half_pos hp])
  filter_upwards [Bne,nearN,near l,near r,nL,nR] with s nz Ns nl nr l' r'
  obtain ⟨H,f,cf,ci,z,fix,_,fl,fr,out,act,seg⟩ :=
    chord_two_feet nz.symm hp (by linarith : l+2*h≤r) l'.le r'.le
  have far {u : ℝ} {x : Space} (miss : x∉W) (nu : dist (edge A (B s) u) (edge A (B b) u)<m/2)
      (ballW : ball (edge A (B b) u) m ⊆ W) : h*‖B s-A‖ ≤ dist x (edge A (B s) u) := by
    by_contra! bad
    apply miss; apply ballW
    apply (dist_triangle x (edge A (B s) u) (edge A (B b) u)).trans_lt
    change dist x (edge A (B s) u) + dist (edge A (B s) u) (edge A (B b) u) < m
    nlinarith [mul_lt_mul_of_pos_left Ns hp]
  refine ⟨H,f,cf,ci,z,fun t x hx => fix t x (far hx nl ((ball_subset_ball (min_le_left ..)).trans dl))
    (far hx nr ((ball_subset_ball (min_le_right ..)).trans er)),?_,?_,fl,fr,act,seg⟩
  · apply out <;> simp only [zero_sub,abs_neg,abs_of_pos hl,abs_of_pos (hl.trans lr)] <;> linarith
  · apply out <;> rw [abs_of_nonneg (by linarith)] <;> linarith

end
end Trefoil.Tangle
