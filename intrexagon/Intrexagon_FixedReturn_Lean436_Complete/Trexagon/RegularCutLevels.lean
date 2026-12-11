import TrexagonCompat
import GoodPlaneExtraction
import Mathlib.Analysis.Calculus.MeanValue

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

abbrev PlaneEquation := (Space →L[ℝ] ℝ) × ℝ
noncomputable def TransverseEquation (K : AnalyticKnot) (p : PlaneEquation) : Prop :=
  ∀ t, p.1 (K.curve t)=p.2 → p.1 (deriv K.curve t)≠0

private theorem periodic_velocity (K : AnalyticKnot) : Function.Periodic (deriv K.curve) 1 := by
  intro t
  have d := ((K.analytic (t+1) trivial).differentiableAt.hasDerivAt.scomp t ((hasDerivAt_id t).add_const 1))
  change HasDerivAt (fun s => K.curve (s+1)) (1 • deriv K.curve (t+1)) t at d
  rw [funext K.periodic,one_smul] at d
  exact d.deriv.symm

theorem finite_critical_intercepts (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (N : Space →L[ℝ] ℝ) (nz : N≠0) :
    {c : ℝ | ¬TransverseEquation K (N,c)}.Finite := by
  classical
  let f (t : ℝ) := N (K.curve t)
  have an (t) : AnalyticAt ℝ f t := (N.analyticAt _).comp (K.analytic t trivial)
  have val (t) : deriv f t=N (deriv K.curve t) :=
    (N.hasFDerivAt.comp_hasDerivAt t (K.analytic t trivial).differentiableAt.hasDerivAt).deriv
  have der : AnalyticOnNhd ℝ (deriv f) univ := fun t _ => (an t).deriv
  let S := {t∈Icc (0:ℝ) 1 | deriv f t=0}
  have fin : S.Finite := by
    by_contra infinite
    obtain ⟨z,_,acc⟩ := (show S.Infinite from infinite).exists_accPt_of_subset_isCompact isCompact_Icc (fun _ h => h.1)
    have frequentlyZero : ∃ᶠ t in 𝓝[≠] z, deriv f t=0 := (frequently_mem_iff_neBot.mpr acc).mono (fun t h => h.2)
    have all := der.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) frequentlyZero
    exact np ⟨N,nz,fun t => is_const_of_deriv_eq_zero (fun t => (an t).differentiableAt)
      (fun x => all (mem_univ x)) t 0⟩
  apply (fin.image f).subset
  intro c bad
  by_contra absent
  apply bad
  intro t hit tangent
  apply absent
  have curve := K.periodic.sub_int_mul_eq (x:=t) ⌊t⌋
  have vel := (periodic_velocity K).sub_int_mul_eq (x:=t) ⌊t⌋
  have cv : K.curve (Int.fract t)=K.curve t := by simpa only [Int.fract,mul_one] using! curve
  have dv : deriv K.curve (Int.fract t)=deriv K.curve t := by simpa only [Int.fract,mul_one] using! vel
  refine ⟨Int.fract t,⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩,?_⟩
  · rw [val,dv]; exact tangent
  · change N (K.curve (Int.fract t))=c; rwa [cv]

theorem transverse_equations_open (K : AnalyticKnot) : IsOpen {p | TransverseEquation K p} := by
  let bad : Set (PlaneEquation × Time) := {z | z.1.1 (K.curve z.2)=z.1.2 ∧ z.1.1 (deriv K.curve z.2)=0}
  have ct : Continuous (fun z : PlaneEquation × Time => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have c := K.analytic.contDiff (n:=1)
  have closed : IsClosed bad := (isClosed_eq (continuous_fst.fst.clm_apply (c.continuous.comp ct))
    continuous_fst.snd).inter (isClosed_eq (continuous_fst.fst.clm_apply ((c.continuous_deriv (by norm_num)).comp ct))
    continuous_const)
  have exactly : {p | TransverseEquation K p}=(Prod.fst '' bad)ᶜ := by
    ext p; constructor
    · rintro h ⟨⟨q,t⟩,bad,rfl⟩; exact h t bad.1 bad.2
    · intro off t hit tangent
      apply off
      let s : Time := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
      have cv : K.curve s=K.curve t := by change K.curve (Int.fract t)=K.curve t; simpa only [Int.fract,mul_one] using! K.periodic.sub_int_mul_eq (x:=t) ⌊t⌋
      have dv : deriv K.curve s=deriv K.curve t := by change deriv K.curve (Int.fract t)=deriv K.curve t; simpa only [Int.fract,mul_one] using! (periodic_velocity K).sub_int_mul_eq (x:=t) ⌊t⌋
      exact ⟨(p,s),⟨cv.symm ▸ hit,dv.symm ▸ tangent⟩,rfl⟩
  rw [exactly]; exact (isClosedMap_fst_of_compactSpace _ closed).isOpen_compl

theorem transverse_intercepts_dense (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (N : Space →L[ℝ] ℝ) (nz : N≠0) : Dense {c : ℝ | TransverseEquation K (N,c)} := by
  apply dense_iff_inter_open.mpr
  intro U oU ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨ε,ep,bsub⟩ := Metric.mem_nhds_iff.mp (oU.mem_nhds hx)
  by_contra none
  apply Ioo_infinite (show x-ε<x+ε by linarith) ((finite_critical_intercepts K np N nz).subset (fun c hc => ?_))
  intro good
  exact none ⟨c,bsub (show c∈Metric.ball x ε by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hc.1,hc.2]),good⟩

end
end Trefoil.OneHole.Extraction
