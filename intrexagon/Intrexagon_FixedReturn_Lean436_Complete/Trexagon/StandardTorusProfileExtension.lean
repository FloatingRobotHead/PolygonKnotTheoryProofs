import TrexagonCompat
import StandardTorusRadial

namespace Trefoil.Diagram.TwoStrand
open Set Filter Metric
open scoped Topology
noncomputable section

private def weight (p : Plane) : ℝ := min 1 (max 0 (2*‖p‖-1))

private theorem weight_cont : Continuous weight := by unfold weight; fun_prop
private theorem weight_nonneg (p : Plane) : 0≤weight p := le_min zero_le_one (le_max_left ..)
private theorem weight_unit {p : Plane} (hn : ‖p‖=1) : weight p=1 := by simp [weight,hn]; norm_num

private def fade (f : Plane → ℝ) (p : Plane) := weight p*f p

private theorem continuous_fade {f : Plane → ℝ} (h : ∀ p≠0, ContinuousAt f p) : Continuous (fade f) := by
  apply continuous_iff_continuousAt.mpr; intro p
  by_cases hp : p=0
  · subst p
    have small : ∀ᶠ x : Plane in 𝓝 0, ‖x‖ < 1/2 := by
      apply (continuous_norm.tendsto (0 : Plane)).eventually_lt_const; norm_num
    have zero : fade f =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [small] with x hx
      simp [fade,weight, max_eq_left (by linarith : 2*‖x‖-1≤0)]
    exact continuousAt_const.congr_of_eventuallyEq zero
  · exact weight_cont.continuousAt.mul (h p hp)

theorem extend_marks (a b c d : Plane → ℝ)
    (ca : ∀ p≠0, ContinuousAt a p) (cb : ∀ p≠0, ContinuousAt b p)
    (cc : ∀ p≠0, ContinuousAt c p) (cd : ∀ p≠0, ContinuousAt d p)
    (ap : ∀ p≠0, 0<a p) (cp : ∀ p≠0, 0<c p)
    (ab : ∀ p≠0, a p≤b p) (ce : ∀ p≠0, c p≤d p)
    (eq : ∀ p≠0, a p=b p ↔ c p=d p) :
    ∃ ε>0, ∃ A B C D : C(Plane,ℝ), (∀ p, 0<A p) ∧ (∀ p, 0<C p) ∧
      (∀ p, A p≤B p) ∧ (∀ p, C p≤D p) ∧ (∀ p, A p=B p ↔ C p=D p) ∧
      ∀ p : Plane, ‖p‖=1 → ε+A p=a p ∧ ε+B p=b p ∧ ε+C p=c p ∧ ε+D p=d p := by
  let sphere := Metric.sphere (0:Plane) 1
  have nn {p : Plane} (h : p∈sphere) : p≠0 := by intro e; subst p; simpa [sphere] using! h
  have ne : sphere.Nonempty := by
    refine ⟨((1:ℝ),0),?_⟩
    simp [sphere,mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  have cont : ContinuousOn (fun p => min (a p) (c p)) sphere := fun p h =>
    ((ca p (nn h)).min (cc p (nn h))).mono_left nhdsWithin_le_nhds
  obtain ⟨m,hm,mn⟩ := (isCompact_sphere (0:Plane) 1).exists_isMinOn ne cont
  let δ := min (a m) (c m)
  have dp : 0<δ := lt_min (ap m (nn hm)) (cp m (nn hm))
  let ε := δ/2
  let lo (f : Plane → ℝ) (p : Plane) := ε + fade (fun x => max 0 (f x-δ)) p
  let gap (f g : Plane → ℝ) := fade (fun x => g x-f x)
  have clo {f : Plane → ℝ} (hf : ∀ p≠0, ContinuousAt f p) : Continuous (lo f) := by
    have h : ∀ x≠0, ContinuousAt (fun p => max 0 (f p-δ)) x := fun x hx =>
      continuousAt_const.max ((hf x hx).sub continuousAt_const)
    have hc := continuous_fade h
    exact continuous_const.add hc
  have cgp {f g : Plane → ℝ} (hf : ∀ p≠0, ContinuousAt f p) (hg : ∀ p≠0, ContinuousAt g p) : Continuous (gap f g) :=
    continuous_fade (fun x hx => (hg x hx).sub (hf x hx))
  have lpos (f : Plane → ℝ) (p : Plane) : 0<lo f p := add_pos_of_pos_of_nonneg (half_pos dp)
    (mul_nonneg (weight_nonneg p) (le_max_left ..))
  have gnonneg (f g : Plane → ℝ) (fg : ∀ p≠0,f p≤g p) (p : Plane) : 0≤gap f g p := by
    by_cases hp : p=0
    · subst p; simp [gap,fade,weight]
    · exact mul_nonneg (weight_nonneg p) (sub_nonneg.mpr (fg p hp))
  refine ⟨ε,half_pos dp,⟨lo a,clo ca⟩,⟨fun p => lo a p+gap a b p,(clo ca).add (cgp ca cb)⟩,
    ⟨lo c,clo cc⟩,⟨fun p => lo c p+gap c d p,(clo cc).add (cgp cc cd)⟩,
    lpos a,lpos c,fun p => le_add_of_nonneg_right (gnonneg a b ab p),
    fun p => le_add_of_nonneg_right (gnonneg c d ce p),?_,?_⟩
  · intro p
    change lo a p=lo a p+weight p*(b p-a p) ↔ lo c p=lo c p+weight p*(d p-c p)
    by_cases w : weight p=0
    · simp [w]
    · have pn : p≠0 := by intro z; subst p; simp [weight] at w
      simpa only [left_eq_add,mul_eq_zero,or_iff_right w,sub_eq_zero] using! (eq_comm (a := b p) (b := a p)).trans ((eq p pn).trans (eq_comm (a := c p) (b := d p)))
  · intro p hu
    have h := mn (show p∈sphere by simpa [sphere,mem_sphere,dist_zero_right] using! hu)
    change δ≤min (a p) (c p) at h
    have la := le_trans h (min_le_left ..)
    have lc := le_trans h (min_le_right ..)
    simp only [ContinuousMap.coe_mk,lo,gap,fade,weight_unit hu,one_mul,
      max_eq_right (sub_nonneg.mpr la),max_eq_right (sub_nonneg.mpr lc)]
    dsimp [ε]; constructor <;> (try constructor) <;> (try constructor) <;> ring

end
end Trefoil.Diagram.TwoStrand
