import TrexagonCompat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Trefoil.ShortcutCap
import Trefoil.JetWitness
import Trefoil.Incidence
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Trefoil.Cap
open Set Filter
open scoped Topology

private theorem separate {x y : ℝ → ℝ} (dx : Differentiable ℝ x) (dy : Differentiable ℝ y)
    {a b : ℝ} (ab : a<b) (mx : StrictMonoOn x (Icc a b))
    (pos : ∀ t ∈ Ioo a b, 0<deriv x t)
    (uniq : InjOn (fun t => deriv y t / deriv x t) (Ioo a b))
    {u : ℝ} (hu : u ∈ Ioo a b) (s : ℝ)
    (ex : x u = (1-s)*x b+s*x a) : y u ≠ (1-s)*y b+s*y a := by
  intro ey
  let F (t : ℝ) := (y t-y a)*(x b-x a)-(x t-x a)*(y b-y a)
  let D (t : ℝ) := deriv y t*(x b-x a)-deriv x t*(y b-y a)
  have derivF (t) : HasDerivAt F (D t) t :=
    (((dy t).hasDerivAt.sub_const _).mul_const _).sub (((dx t).hasDerivAt.sub_const _).mul_const _)
  have cf := continuous_iff_continuousAt.mpr (fun t => (derivF t).continuousAt)
  have z : F u=0 := by dsimp [F];rw [ex,ey];ring
  obtain ⟨l,hl,L⟩ := exists_hasDerivAt_eq_zero hu.1 cf.continuousOn
    (show F a=F u by rw [z];simp [F]) (fun t _ => derivF t)
  obtain ⟨r,hr,R⟩ := exists_hasDerivAt_eq_zero hu.2 cf.continuousOn
    (show F u=F b by rw [z];simp [F,mul_comm]) (fun t _ => derivF t)
  have left : l ∈ Ioo a b := ⟨hl.1,hl.2.trans hu.2⟩
  have right : r ∈ Ioo a b := ⟨hu.1.trans hr.1,hr.2⟩
  have gap := mx (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab
  have slope (t) (ht : t ∈ Ioo a b) (h : D t=0) :
      deriv y t / deriv x t = (y b-y a)/(x b-x a) := by
    apply (div_eq_div_iff (pos _ ht).ne' (sub_pos.mpr gap).ne').mpr
    exact (sub_eq_zero.mp h).trans (mul_comm _ _)
  exact (hl.2.trans hr.1).ne (uniq left right ((slope l left L).trans (slope r right R).symm))

theorem one_sided_injective {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a)
    (changing : ¬ ∀ᶠ t in 𝓝 a, deriv f t=0) :
    ∃ b>a, InjOn f (Ioo a b) := by
  obtain ⟨n,g,ag,gn,fac⟩ := hf.deriv.exists_eventuallyEq_pow_smul_nonzero_iff.mpr changing
  have signed : (∀ᶠ t in 𝓝[>] a, 0<deriv f t) ∨ (∀ᶠ t in 𝓝[>] a, deriv f t<0) := by
    rcases lt_or_gt_of_ne gn with neg|pos
    · right
      filter_upwards [fac.filter_mono nhdsWithin_le_nhds,
        (ag.continuousAt.eventually_lt continuousAt_const neg).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t eq h ht
      rw [eq,smul_eq_mul]; exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr (show a<t from ht)) _) h
    · left
      filter_upwards [fac.filter_mono nhdsWithin_le_nhds,
        (continuousAt_const.eventually_lt ag.continuousAt pos).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t eq h ht
      rw [eq,smul_eq_mul]; exact mul_pos (pow_pos (sub_pos.mpr (show a<t from ht)) _) h
  have localC : ∀ᶠ t in 𝓝[>] a, ContinuousAt f t :=
    (hf.eventually_analyticAt.mono fun _ h => h.continuousAt).filter_mono nhdsWithin_le_nhds
  rcases signed with h|h
  · obtain ⟨b,ab,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and localC)
    exact ⟨b,ab,(strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun t ht => (sub ht).2.continuousWithinAt) (fun t ht => (sub (interior_subset ht)).1)).injOn⟩
  · obtain ⟨b,ab,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and localC)
    exact ⟨b,ab,(strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun t ht => (sub ht).2.continuousWithinAt) (fun t ht => (sub (interior_subset ht)).1)).injOn⟩

noncomputable def xySlope (K : AnalyticKnot) (t : ℝ) : ℝ :=
  deriv (fun s => K.curve s 1) t / deriv (fun s => K.curve s 0) t

theorem initial_shortcuts (K : AnalyticKnot) (a : ℝ)
    (forward : 0<deriv (fun s => K.curve s 0) a)
    (turning : ¬ ∀ᶠ t in 𝓝 a, deriv (xySlope K) t=0) :
    ∃ b>a, ∀ t ∈ Ioo a b, t ∈ regularTimes K a True := by
  let x (t : ℝ) : ℝ := K.curve t 0
  let y (t : ℝ) : ℝ := K.curve t 1
  have X (t) : AnalyticAt ℝ x t := K.coordAt 0 t
  have Y (t) : AnalyticAt ℝ y t := K.coordAt 1 t
  have hs : AnalyticAt ℝ (xySlope K) a := (Y a).deriv.div (X a).deriv forward.ne'
  obtain ⟨b,ab,inj⟩ := one_sided_injective hs turning
  have ev := (continuousAt_const.eventually_lt (X a).deriv.continuousAt forward).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)
  obtain ⟨c,ac,p⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  refine ⟨min b (min c (a+1)),lt_min ab (lt_min ac (by linarith)),?_⟩
  intro t ht
  have B := lt_min_iff.mp ht.2
  have C := lt_min_iff.mp B.2
  have sub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right B.1.le
  have pos (s) (m : s ∈ Ioo a t) : 0<deriv x s := p ⟨m.1,m.2.trans C.1⟩
  have mono := strictMonoOn_of_deriv_pos (convex_Icc a t)
    (show ContinuousOn x (Icc a t) from (continuous_iff_continuousAt.mpr fun s => (X s).continuousAt).continuousOn)
    (by rw [interior_Icc]; exact pos)
  have apart {u : ℝ} (hu : u ∈ Ioo a t) := separate (fun s => (X s).differentiableAt) (fun s => (Y s).differentiableAt)
    ht.1 mono pos (inj.mono sub) hu
  have no : ¬contact K a t := by
    rintro ⟨u,hu,s,_,e⟩
    have E : K.curve u = edge (K.curve t) (K.curve a) (1-s) := by
      rw [e]; simp [edge,add_comm]
    exact apart hu _ (congrArg (fun z : Space => z 0) E) (congrArg (fun z : Space => z 1) E)
  exact ⟨⟨ht.1,C.2⟩,no,iff_true_intro (shortcut_unknot K ht.1 mono (fun u hu s _ => apart hu s))⟩
end Trefoil.Cap
