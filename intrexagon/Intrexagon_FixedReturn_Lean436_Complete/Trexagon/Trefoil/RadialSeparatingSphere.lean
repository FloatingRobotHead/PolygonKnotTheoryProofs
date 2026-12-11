import TrexagonCompat
import Trefoil.Clearance
import Trefoil.Statement
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Trefoil
open Set Filter Metric
open scoped Topology Manifold ContDiff
noncomputable section

private theorem separating_radius {S T : Set Space} (cs : IsCompact S) (ct : IsCompact T)
    (origin : (0:Space)∈S) (clear : Disjoint (radial S) T) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ (∀ d, 0<f d) ∧
      (∀ d x, x∈S → x=‖x‖ • d → ‖x‖<f d) ∧
      ∀ d y, y∈T → y=‖y‖ • d → f d<‖y‖ := by
  let rad (d : Space) := {r : ℝ | 0<r ∧ (∀ x∈S, x=‖x‖ • d → ‖x‖<r) ∧
    ∀ y∈T, y=‖y‖ • d → r<‖y‖}
  have convex (d) : Convex ℝ (rad d) := by
    apply Set.OrdConnected.convex
    constructor
    intro x hx y hy z hz
    exact ⟨hx.1.trans_le hz.1,fun u hu eq => (hx.2.1 u hu eq).trans_le hz.1,
      fun u hu eq => hz.2.trans_lt (hy.2.2 u hu eq)⟩
  have localChoice (d : Space) : ∃ r : ℝ, ∀ᶠ v in 𝓝 d, r∈rad v := by
    let ray := {x : Space | x=‖x‖ • d}
    have closed : IsClosed ray := isClosed_eq continuous_id (continuous_norm.smul continuous_const)
    obtain ⟨x,⟨xs,xd⟩,big⟩ := (cs.inter_right closed).exists_isMaxOn
      (show (S∩ray).Nonempty from ⟨0,origin,by simp [ray]⟩) continuous_norm.continuousOn
    have radius : ∃ r, 0<r ∧ (∀ z∈S∩ray, ‖z‖<r) ∧ ∀ z∈T∩ray, r<‖z‖ := by
      by_cases ne : (T∩ray).Nonempty
      · obtain ⟨y,⟨yt,yd⟩,small⟩ := (ct.inter_right closed).exists_isMinOn ne continuous_norm.continuousOn
        have gap : ‖x‖<‖y‖ := by
          by_contra! wrong
          apply Set.disjoint_left.mp clear _ yt
          by_cases zero : x=0
          · have yz : y=0 := norm_eq_zero.mp (le_antisymm (zero ▸ wrong |>.trans_eq (norm_zero)) (norm_nonneg _))
            exact ⟨(1,0),⟨by simp,origin⟩,by simp [yz]⟩
          · have xp := norm_pos_iff.mpr zero
            refine ⟨(‖y‖/‖x‖,x),⟨⟨div_nonneg (norm_nonneg _) xp.le,(div_le_one xp).mpr wrong⟩,xs⟩,?_⟩
            change (‖y‖/‖x‖) • x=y
            calc
              _ = (‖y‖/‖x‖) • (‖x‖ • d) := congrArg ((‖y‖/‖x‖) • ·) xd
              _ = y := by rw [smul_smul,div_mul_cancel₀ _ xp.ne']; exact yd.symm
        refine ⟨(‖x‖+‖y‖)/2,by linarith [norm_nonneg x],fun z hz => (big hz).trans_lt (by linarith),
          fun z hz => (show (‖x‖+‖y‖)/2<‖y‖ by linarith).trans_le (small hz)⟩
      · exact ⟨‖x‖+1,by positivity,fun z hz => (big hz).trans_lt (lt_add_one _),fun z hz => (ne ⟨z,hz⟩).elim⟩
    obtain ⟨r,rp,left,right⟩ := radius
    have openRay : IsOpen {p : Space × Space | p.2≠‖p.2‖ • p.1} :=
      isOpen_ne_fun continuous_snd (continuous_snd.norm.smul continuous_fst)
    have low : ∀ᶠ v in 𝓝 d, ∀ x∈S, x≠‖x‖ • v ∨ ‖x‖<r := by
      apply cs.eventually_forall_of_forall_eventually
      intro z hz
      apply (openRay.union (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
      exact or_iff_not_imp_left.mpr (fun h => left z ⟨hz,not_not.mp h⟩)
    have high : ∀ᶠ v in 𝓝 d, ∀ y∈T, y≠‖y‖ • v ∨ r<‖y‖ := by
      apply ct.eventually_forall_of_forall_eventually
      intro z hz
      apply (openRay.union (isOpen_lt continuous_const continuous_snd.norm)).mem_nhds
      exact or_iff_not_imp_left.mpr (fun h => right z ⟨hz,not_not.mp h⟩)
    refine ⟨r,?_⟩
    filter_upwards [low,high] with v lo hi
    exact ⟨rp,fun x hx eq => (lo x hx).resolve_left (not_not.mpr eq),
      fun y hy eq => (hi y hy).resolve_left (not_not.mpr eq)⟩
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) 𝓘(ℝ,Space) convex localChoice
  exact ⟨f,f.contMDiff.contDiff.of_le (by simp),fun d => (hf d).1,
    fun d => (hf d).2.1,fun d => (hf d).2.2⟩

private def rayDirection (x : Space) := ‖x‖⁻¹ • x

private theorem positive_ray_direction {c : ℝ} (cp : 0<c) (x : Space) :
    rayDirection (c • x)=rayDirection x := by
  simp [rayDirection,norm_smul,Real.norm_of_nonneg cp.le,smul_smul,cp.ne',mul_comm,mul_left_comm]

private theorem continuous_radial_scale (f : Space → ℝ) (cf : Continuous f) :
    Continuous (fun x : Space => f (rayDirection x) • x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases zero : x=0
  · subst x
    obtain ⟨M,bound⟩ := ((isCompact_closedBall (0:Space) 1).image cf).isBounded.exists_norm_le
    have size (x : Space) : rayDirection x∈closedBall 0 1 := by
      rw [mem_closedBall_zero_iff,rayDirection,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
      by_cases xz : x=0 <;> simp [xz,norm_pos_iff.mpr]
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [smul_zero,dist_zero_right]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g:=fun x : Space => M*‖x‖)
    · intro y; rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bound _ (mem_image_of_mem f (size y))) (norm_nonneg y)
    · simpa using! (continuous_const.mul continuous_norm).tendsto (0:Space)
  · exact (cf.continuousAt.comp ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr zero)).smul continuousAt_id)).smul continuousAt_id

theorem sphere_of_clear_radial_contraction {S T : Set Space} (cs : IsCompact S) (ct : IsCompact T)
    (origin : (0:Space)∈S) (clear : Disjoint (radial S) T) :
    ∃ H : Space ≃ₜ Space, MapsTo H S (ball 0 1) ∧ MapsTo H T (closedBall 0 1)ᶜ ∧
      H 0=0 ∧ (∀ x (c : ℝ), 0<c → H (c • x)=c • H x) ∧
      ∀ x : Space, x≠0 → ContDiffAt ℝ 1 (fun y => ‖H y‖) x := by
  obtain ⟨f,cf,pos,lo,hi⟩ := separating_radius cs ct origin clear
  let H : Space ≃ₜ Space := {
    toFun := fun x => (f (rayDirection x))⁻¹ • x
    invFun := fun x => f (rayDirection x) • x
    left_inv := fun x => by dsimp only; rw [positive_ray_direction (inv_pos.mpr (pos _)),smul_inv_smul₀ (pos _).ne']
    right_inv := fun x => by dsimp only; rw [positive_ray_direction (pos _),inv_smul_smul₀ (pos _).ne']
    continuous_toFun := continuous_radial_scale _ (cf.continuous.inv₀ (fun d => (pos d).ne'))
    continuous_invFun := continuous_radial_scale f cf.continuous }
  have value (x : Space) : ‖H x‖=‖x‖/f (rayDirection x) := by
    change ‖(f (rayDirection x))⁻¹ • x‖=_
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (pos _).le,div_eq_inv_mul]
  have rep (x : Space) : x=‖x‖ • rayDirection x := by
    by_cases hx : x=0
    · simp [hx]
    · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm
  refine ⟨H,fun x hs => mem_ball_zero_iff.mpr ((value x) ▸ (div_lt_one (pos _)).mpr (lo _ x hs (rep x))),
    fun y ht hy => ?_,by exact smul_zero (f (rayDirection 0))⁻¹,?_,?_⟩
  · exact (not_le_of_gt ((one_lt_div (pos _)).mpr (hi _ y ht (rep y)))) ((value y) ▸ mem_closedBall_zero_iff.mp hy)
  · intro x c cp
    change (f (rayDirection (c • x)))⁻¹ • c • x=c • (f (rayDirection x))⁻¹ • x
    rw [positive_ray_direction cp,smul_comm]
  · intro x hx
    simp_rw [value]
    have dir : ContDiffAt ℝ 1 rayDirection x := ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    exact (contDiffAt_id.norm ℝ hx).div (cf.contDiffAt.comp x dir) (pos _).ne'

end
end Trefoil
