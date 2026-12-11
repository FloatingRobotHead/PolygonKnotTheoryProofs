import TrexagonCompat
import Trefoil.Shear
import Trefoil.Incidence

namespace Trefoil
open Set Filter
open scoped Topology

def endpointTangent (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∃ c : ℝ, K.curve t-K.curve a = c • deriv K.curve t

theorem finite_endpoint_tangents (K : AnalyticKnot) (a lo hi : ℝ) :
    {t ∈ Icc lo hi | endpointTangent K a t}.Finite := by
  obtain ⟨j,J⟩ : ∃ j, deriv K.curve a j≠0 := by
    by_contra! h; exact K.regular a (by ext i; exact h i)
  let x (s : ℝ) : ℝ := K.curve s j
  have X (s) : AnalyticAt ℝ x s := K.coordAt j s
  have cx := continuous_iff_continuousAt.mpr (fun s => (X s).continuousAt)
  obtain ⟨m,_,maxOn⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) cx.continuousOn
  have maximal (s) : x s≤x m := by
    obtain ⟨u,hu,e⟩ := K.periodic.exists_mem_Ico₀ zero_lt_one s
    change K.curve s j≤_
    rw [e]; exact maxOn (Ico_subset_Icc_self hu)
  have maxM : IsLocalMax x m := Eventually.of_forall maximal
  have vel0 : deriv K.curve m j=0 := (Cap.coordinate_velocity K j m).symm.trans maxM.deriv_eq_zero
  have gap : x m≠x a := by
    intro e
    have maxA : IsLocalMax x a := Eventually.of_forall (fun s => (maximal s).trans_eq e)
    exact J ((Cap.coordinate_velocity K j a).symm.trans maxA.deriv_eq_zero)
  by_contra infiniteHits
  obtain ⟨z,_,hz⟩ := (show {t ∈ Icc lo hi | endpointTangent K a t}.Infinite from infiniteHits).exists_accPt_of_subset_isCompact
    isCompact_Icc (fun _ h => h.1)
  apply K.regular m
  ext i
  let y (s : ℝ) : ℝ := K.curve s i
  let F (s : ℝ) := (x s-x a)*deriv y s - (y s-y a)*deriv x s
  have Y (s) : AnalyticAt ℝ y s := K.coordAt i s
  have analytic : AnalyticOnNhd ℝ F univ := fun s _ =>
    (((X s).sub analyticAt_const).mul (Y s).deriv).sub (((Y s).sub analyticAt_const).mul (X s).deriv)
  have freq : ∃ᶠ t in 𝓝[≠] z, F t=0 := (frequently_mem_iff_neBot.mpr hz).mono (by
    intro t h
    obtain ⟨c,eq⟩ := h.2
    have A := congrArg (fun q : Space => q j) eq
    have B := congrArg (fun q : Space => q i) eq
    change K.curve t j-K.curve a j=c*deriv K.curve t j at A
    change K.curve t i-K.curve a i=c*deriv K.curve t i at B
    dsimp [F,x,y]; rw [Cap.coordinate_velocity,Cap.coordinate_velocity,A,B];ring)
  have M := analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) freq (mem_univ m)
  change (x m-x a)*deriv y m-(y m-y a)*deriv x m=0 at M
  rw [maxM.deriv_eq_zero,mul_zero,sub_zero] at M
  exact (Cap.coordinate_velocity K i m).symm.trans ((mul_eq_zero.mp M).resolve_left (sub_ne_zero.mpr gap))
end Trefoil
