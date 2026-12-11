import TrexagonCompat
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace Trefoil.MovingFocus
open Filter Set
open scoped Topology

theorem quadratic_projected_crossing {x y d : ℝ → ℝ}
    (hx : ContinuousAt x 0) (hd : ContinuousAt d 0)
    (xn : x 0 ≠ 0) (dn : d 0 ≠ 0)
    (hy : AnalyticAt ℝ y 0) (ord : hy.order = 2) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0),
      x q.1 * q.2 = d q.2 * y q.1 →
      (|k| / 2) * q.1^2 ≤ |q.2| ∧ |q.2| ≤ (2*|k|)*q.1^2 ∧
      (q.1 ≠ 0 → 0 < k*q.2) := by
  obtain ⟨a,ha,an,rep⟩ := hy.order_eq_nat_iff (n := 2) |>.mp ord
  let c := fun q : ℝ × ℝ => d q.2 * a q.1 / x q.1
  let k := c (0,0)
  have kn : k ≠ 0 := div_ne_zero (mul_ne_zero dn an) xn
  have tf : Tendsto (@Prod.fst ℝ ℝ) (𝓝 (0,0)) (𝓝 0) := continuous_fst.tendsto _
  have ts : Tendsto (@Prod.snd ℝ ℝ) (𝓝 (0,0)) (𝓝 0) := continuous_snd.tendsto _
  have xt := hx.tendsto.comp tf
  have cc : ContinuousAt c (0,0) :=
    ((hd.tendsto.comp ts).mul (ha.continuousAt.tendsto.comp tf)).div xt xn
  have ck : Tendsto c (𝓝 (0,0)) (𝓝 k) := cc
  have low : ∀ᶠ q in 𝓝 ((0,0) : ℝ×ℝ), |k|/2 < |c q| :=
    ck.abs.eventually_const_lt (by linarith [abs_pos.mpr kn])
  have high : ∀ᶠ q in 𝓝 ((0,0) : ℝ×ℝ), |c q| < 2*|k| :=
    ck.abs.eventually_lt_const (by linarith [abs_pos.mpr kn])
  have sign : ∀ᶠ q in 𝓝 ((0,0) : ℝ×ℝ), 0 < k*c q :=
    (ck.const_mul k).eventually_const_lt (mul_self_pos.mpr kn)
  have rep' := (continuous_fst.tendsto ((0,0) : ℝ×ℝ)).eventually rep
  have xn' := xt.eventually_ne xn
  refine ⟨k,kn,?_⟩
  filter_upwards [low,high,sign,rep',xn'] with q hl hh hs hyq hxq
  intro eq
  have rel : q.2 = c q * q.1^2 := by
    dsimp [c]
    rw [hyq] at eq
    simp only [smul_eq_mul,sub_zero] at eq
    change x q.1 ≠ 0 at hxq
    field_simp [hxq]
    linear_combination eq
  rw [rel,abs_mul,abs_of_nonneg (sq_nonneg q.1)]
  refine ⟨mul_le_mul_of_nonneg_right hl.le (sq_nonneg _),
    mul_le_mul_of_nonneg_right hh.le (sq_nonneg _),?_⟩
  intro sne
  rw [←mul_assoc]
  exact mul_pos hs (sq_pos_of_ne_zero sne)

theorem positive_quadratic_fold {a f : ℝ → ℝ} {S : Set ℝ} (window : S ∈ 𝓝 0)
    (ha : AnalyticAt ℝ a 0) (ap : 0 < a 0)
    (model : f =ᶠ[𝓝 0] fun s => s^2*a s) :
    ∃ r > 0, ∃ h > 0, Icc (-r) r ⊆ S ∧
      (∀ s ∈ Icc (-r) r, 0 ≤ f s) ∧
      ∀ t ∈ Ioo (0:ℝ) h, ∃ l ∈ Ioo (-r) 0, ∃ u ∈ Ioo 0 r,
        deriv f l < 0 ∧ 0 < deriv f u ∧
        ∀ s ∈ Icc (-r) r, f s = t ↔ s = l ∨ s = u := by
  let b := fun s : ℝ => 2*a s + s*deriv a s
  have cb : ContinuousAt b 0 :=
    ((continuousAt_const.mul ha.continuousAt).add (continuousAt_id.mul ha.deriv.continuousAt))
  have bp : 0 < b 0 := by dsimp [b]; linarith
  have localData : ∀ᶠ s in 𝓝 (0:ℝ), AnalyticAt ℝ a s ∧ 0 < b s ∧ 0 < a s :=
    ha.eventually_analyticAt.and
      ((cb.tendsto.eventually_const_lt bp).and (ha.continuousAt.tendsto.eventually_const_lt ap))
  obtain ⟨R,Rp,all⟩ := Metric.eventually_nhds_iff.mp ((localData.and model.eventuallyEq_nhds).and window)
  have hR (s) (hs : dist s 0 < R) := (all hs).1.1
  let r := R/2
  have rp : 0 < r := by dsimp [r]; linarith
  have near {s} (hs : s ∈ Icc (-r) r) : AnalyticAt ℝ a s ∧ 0 < b s ∧ 0 < a s := by
    apply hR
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp [r] at hs
    constructor <;> linarith [hs.1,hs.2]
  have valid {s} (hs : s ∈ Icc (-r) r) : dist s 0 < R := by
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp [r] at hs
    constructor <;> linarith [hs.1,hs.2]
  have germ {s} (hs : s ∈ Icc (-r) r) := (all (valid hs)).1.2
  have rep {s} (hs : s ∈ Icc (-r) r) : f s = s^2*a s := (germ hs).eq_of_nhds
  have c : ContinuousOn f (Icc (-r) r) := fun s hs =>
    (((continuousAt_id.pow 2).mul (near hs).1.continuousAt).congr (germ hs).symm).continuousWithinAt
  have der {s} (hs : s ∈ Icc (-r) r) : deriv f s = s*b s := by
    have d := (((hasDerivAt_id s).pow 2).mul (near hs).1.differentiableAt.hasDerivAt).deriv
    rw [(germ hs).deriv_eq]
    dsimp [b]
    convert! d using 1 <;> simp_all <;> ring
  have left : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc_right rp.le
  have right : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (neg_nonpos.mpr rp.le)
  have ml : StrictAntiOn f (Icc (-r) 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (c.mono left)
    intro s hs
    rw [interior_Icc] at hs
    have hn := left (Ioo_subset_Icc_self hs)
    rw [der hn]
    exact mul_neg_of_neg_of_pos hs.2 (near hn).2.1
  have mr : StrictMonoOn f (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (c.mono right)
    intro s hs
    rw [interior_Icc] at hs
    have hn := right (Ioo_subset_Icc_self hs)
    rw [der hn]
    exact mul_pos hs.1 (near hn).2.1
  have fl : 0 < f (-r) := by
    have mem : -r ∈ Icc (-r) r := left_mem_Icc.mpr (by linarith)
    rw [rep mem]
    exact mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr rp.ne')) (near mem).2.2
  have fr : 0 < f r := by
    have mem : r ∈ Icc (-r) r := right_mem_Icc.mpr (by linarith)
    rw [rep mem]
    exact mul_pos (sq_pos_of_ne_zero rp.ne') (near mem).2.2
  have f0 : f 0 = 0 := by simp [rep (s := 0) ⟨by linarith, rp.le⟩]
  refine ⟨r,rp,min (f (-r)) (f r),lt_min fl fr,fun _ hs => (all (valid hs)).2,fun s hs =>
    by rw [rep hs]; exact mul_nonneg (sq_nonneg _) (near hs).2.2.le,?_⟩
  intro t ht
  obtain ⟨tl,tr⟩ := lt_min_iff.mp ht.2
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc' (by linarith : -r≤0) (c.mono left)
    (show t ∈ Icc (f 0) (f (-r)) by rw [f0]; exact ⟨ht.1.le,tl.le⟩)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc rp.le (c.mono right)
    (show t ∈ Icc (f 0) (f r) by rw [f0]; exact ⟨ht.1.le,tr.le⟩)
  have li : l ∈ Ioo (-r) 0 := by
    refine ⟨lt_of_le_of_ne hl.1 ?_,lt_of_le_of_ne hl.2 ?_⟩
    · intro e; rw [←e] at el; linarith
    · intro e; rw [e,f0] at el; linarith [ht.1]
  have ui : u ∈ Ioo 0 r := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · intro e; rw [←e,f0] at eu; linarith [ht.1]
    · intro e; rw [e] at eu; linarith
  refine ⟨l,li,u,ui,?_,?_,?_⟩
  · rw [der (left hl)]; exact mul_neg_of_neg_of_pos li.2 (near (left hl)).2.1
  · rw [der (right hu)]; exact mul_pos ui.1 (near (right hu)).2.1
  · intro s hs
    constructor
    · intro eq
      rcases le_total s 0 with sl|sr
      · exact Or.inl (ml.injOn ⟨hs.1,sl⟩ hl (eq.trans el.symm))
      · exact Or.inr (mr.injOn ⟨sr,hs.2⟩ hu (eq.trans eu.symm))
    · rintro (rfl|rfl) <;> assumption

theorem two_or_zero_projected_crossings {x y d : ℝ → ℝ}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) (ord : hy.order = 2)
    (xn : x 0 ≠ 0) (hd : ContinuousAt d 0) (dp : 0 < d 0) :
    ∃ k : ℝ, k ≠ 0 ∧ ∃ r > 0, ∀ᶠ Y in 𝓝 (0:ℝ),
      (k*Y < 0 → ∀ s ∈ Icc (-r) r, x s*Y ≠ d Y*y s) ∧
      (0 < k*Y → ∃ l ∈ Ioo (-r) 0, ∃ u ∈ Ioo 0 r,
        deriv (fun s => k*(y s/x s)) l < 0 ∧ 0 < deriv (fun s => k*(y s/x s)) u ∧
        ∀ s ∈ Icc (-r) r, x s*Y = d Y*y s ↔ s = l ∨ s = u) := by
  obtain ⟨a,ha,an,rep⟩ := hy.order_eq_nat_iff (n := 2) |>.mp ord
  let k := a 0 / x 0
  have kn : k ≠ 0 := div_ne_zero an xn
  let g := fun s => k*(y s/x s)
  let b := fun s => k*(a s/x s)
  have ba : AnalyticAt ℝ b 0 := analyticAt_const.mul (ha.div hx xn)
  have bp : 0 < b 0 := mul_self_pos.mpr kn
  have agree : g =ᶠ[𝓝 0] fun s => s^2*b s := by
    filter_upwards [rep] with s h
    simp only [g,b,h,smul_eq_mul,sub_zero]
    ring
  have window : {s | x s ≠ 0} ∈ 𝓝 0 := hx.continuousAt.tendsto.eventually_ne xn
  obtain ⟨r,rp,h,hp,ok,nonneg,crossings⟩ := positive_quadratic_fold window ba bp agree
  let t := fun Y : ℝ => k*(Y/d Y)
  have ct : ContinuousAt t 0 := continuousAt_const.mul (continuousAt_id.div hd dp.ne')
  have t0 : t 0 = 0 := by simp [t]
  have small := ct.tendsto.eventually_lt_const (t0.trans_lt hp)
  refine ⟨k,kn,r,rp,?_⟩
  filter_upwards [small,hd.tendsto.eventually_const_lt dp] with Y hy dY
  have match_iff {s : ℝ} (hs : s ∈ Icc (-r) r) : x s*Y = d Y*y s ↔ g s = t Y := by
    have nx : x s ≠ 0 := ok hs
    dsimp [g,t]
    rw [mul_right_inj' kn,div_eq_div_iff nx dY.ne']
    constructor <;> intro e <;> linear_combination -e
  constructor
  · intro neg s hs eq
    have := (match_iff hs).mp eq
    have tn : t Y < 0 := by
      change k * (Y / d Y) < 0
      rw [←mul_div_assoc]; exact div_neg_of_neg_of_pos neg dY
    linarith [nonneg s hs]
  · intro pos
    have tp : 0 < t Y := by
      change 0 < k * (Y / d Y)
      rw [←mul_div_assoc]; exact div_pos pos dY
    obtain ⟨l,hl,u,hu,dl,du,all⟩ := crossings (t Y) ⟨tp,hy⟩
    exact ⟨l,hl,u,hu,dl,du,fun s hs => (match_iff hs).trans (all s hs)⟩

end Trefoil.MovingFocus
