import Trefoil.RailBandSeparator
import TrexagonCompat
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem analytic_right_sign {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0<f x) ∨ (∀ᶠ x in 𝓝[>] (0:ℝ), f x≤0) := by
  by_cases top : h.order=⊤
  · right
    exact ((h.order_eq_top_iff.mp top).filter_mono nhdsWithin_le_nhds).mono fun _ eq => le_of_eq eq
  lift h.order to ℕ using top with n ord
  obtain ⟨g,ag,nz,fac⟩ := h.order_eq_nat_iff.mp ord.symm
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    filter_upwards [(fac.and (ag.continuousAt.eventually_lt_const neg)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx xp
    rw [hx.1,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_of_lt xp) _) hx.2.le
  · left
    filter_upwards [(fac.and (ag.continuousAt.eventually_const_lt pos)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx xp
    rw [hx.1,sub_zero,smul_eq_mul]
    exact mul_pos (pow_pos xp _) hx.2

structure DiskExitLevels (p q : ℝ → ℝ) (tol : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  normal : a∈Ioo 0 tol
  radial : b∈Ioo 0 tol
  mark : c∈Ioo (0:ℝ) 1
  before : ∀ x∈Icc (0:ℝ) 1, x<c → p x<a ∧ q x<b
  after : ∀ x∈Icc (0:ℝ) 1, c<x → a<p x ∨ b<q x
  face : (p c=a ∧ q c<b ∧ 0<deriv p c) ∨ (p c<a ∧ q c=b ∧ 0<deriv q c)

private theorem exit_of_increasing {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    (p0 : p 0=0) (q0 : q 0=0) (esc : ∀ s∈Ioc (0:ℝ) 1, 0<max (p s) (q s))
    {good : ℝ → Prop} (nearby : ∀ᶠ x in 𝓝[>] (0:ℝ), good x)
    (inc : ∀ᶠ x in 𝓝[>] (0:ℝ), 0<deriv p x) {tol : ℝ} (tp : 0<tol) :
    ∃ Z : DiskExitLevels p q tol, good Z.c := by
  obtain ⟨d,dp,inside⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inc.and nearby)
  let e := min d 1/2
  have ep : 0<e := half_pos (lt_min dp zero_lt_one)
  have ed : e≤d := (half_le_self (le_min dp.le zero_le_one)).trans (min_le_left ..)
  have e1 : e<1 := (half_lt_self (lt_min dp zero_lt_one)).trans_le (min_le_right ..)
  have mono : StrictMonoOn p (Icc 0 e) := strictMonoOn_of_deriv_pos (convex_Icc ..) cp.continuousOn (by
    rw [interior_Icc]; intro x hx; exact (inside ⟨hx.1,hx.2.le.trans ed⟩).1)
  obtain ⟨s,hs,lb⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e1.le)
    (cp.max cq).continuousOn
  let b := min tol (max (p s) (q s))/2
  have bp : 0<b := half_pos (lt_min tp (esc s ⟨ep.trans_le hs.1,hs.2⟩))
  have bsmall : b<tol ∧ b<max (p s) (q s) :=
    ⟨(by dsimp [b]; linarith [min_le_left tol (max (p s) (q s))]),
     (by dsimp [b]; linarith [min_le_right tol (max (p s) (q s)),esc s ⟨ep.trans_le hs.1,hs.2⟩])⟩
  have both := (cp.continuousAt (x:=0)).eventually_lt_const (p0 ▸ bp) |>.and
    ((cq.continuousAt (x:=0)).eventually_lt_const (q0 ▸ bp))
  obtain ⟨u,up,near⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (both.filter_mono nhdsWithin_le_nhds)
  let c := min u e
  have cpp : 0<c := lt_min up ep
  have ce : c≤e := min_le_right ..
  have cu : c≤u := min_le_left ..
  have pc := near (show c∈Ioc 0 u from ⟨cpp,cu⟩)
  have ap : 0<p c := p0 ▸ mono (left_mem_Icc.mpr ep.le) ⟨cpp.le,ce⟩ cpp
  refine ⟨⟨p c,b,c,⟨ap,pc.1.trans bsmall.1⟩,⟨bp,bsmall.1⟩,⟨cpp,ce.trans_lt e1⟩,?_,?_,
    .inl ⟨rfl,pc.2,(inside ⟨cpp,ce.trans ed⟩).1⟩⟩,(inside ⟨cpp,ce.trans ed⟩).2⟩
  · intro x hx xc
    refine ⟨mono ⟨hx.1,xc.le.trans ce⟩ ⟨cpp.le,ce⟩ xc,?_⟩
    rcases hx.1.eq_or_lt with h|h
    · simpa only [←h,q0] using! bp
    · exact (near ⟨h,xc.le.trans cu⟩).2
  · intro x hx cx
    by_cases xe : x≤e
    · exact .inl (mono ⟨cpp.le,ce⟩ ⟨hx.1,xe⟩ cx)
    · have high := bsmall.2.trans_le (lb (show x∈Icc e 1 from ⟨le_of_not_ge xe,hx.2⟩))
      exact (lt_max_iff.mp high).imp_left (lt_trans pc.1)

theorem analytic_disk_exit_direction {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    (ap : AnalyticAt ℝ p 0) (aq : AnalyticAt ℝ q 0)
    (p0 : p 0=0) (q0 : q 0=0) (esc : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<max (p s) (q s))
    : (∀ᶠ x in 𝓝[>] (0:ℝ), 0<deriv p x) ∨ (∀ᶠ x in 𝓝[>] (0:ℝ), 0<deriv q x) := by
  rcases analytic_right_sign ap.deriv with pos|pn
  · exact .inl pos
  rcases analytic_right_sign aq.deriv with pos|qn
  · exact .inr pos
  obtain ⟨d,dp,all⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (((pn.and qn).and ((ap.eventually_analyticAt.and aq.eventually_analyticAt).filter_mono nhdsWithin_le_nhds)).and esc)
  let c := min d 1
  have cp' : 0<c := lt_min dp zero_lt_one
  have stay {f : ℝ → ℝ} (cf : Continuous f) (zero : f 0=0)
      (hyp : ∀ x∈Ioo 0 c, deriv f x≤0 ∧ DifferentiableAt ℝ f x) : f c≤0 := by
    have anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 c) cf.continuousOn
      (by rw [interior_Icc]; exact fun x hx => (hyp x hx).2.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun x hx => (hyp x hx).1)
    exact zero ▸ anti (left_mem_Icc.mpr cp'.le) (right_mem_Icc.mpr cp'.le) cp'.le
  have info {x : ℝ} (h : x∈Ioo 0 c) := (all (show x∈Ioc 0 d from ⟨h.1,h.2.le.trans (min_le_left ..)⟩)).1
  exact ((not_lt_of_ge (max_le (stay cp p0 (fun _ h => ⟨(info h).1.1,(info h).2.1.differentiableAt⟩))
    (stay cq q0 (fun _ h => ⟨(info h).1.2,(info h).2.2.differentiableAt⟩)))) ((all ⟨cp',min_le_left ..⟩).2)).elim

theorem disk_exit_levels_of_increase {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    (p0 : p 0=0) (q0 : q 0=0) (esc : ∀ s∈Ioc (0:ℝ) 1, 0<max (p s) (q s))
    (direction : (∀ᶠ x in 𝓝[>] (0:ℝ), 0<deriv p x) ∨ (∀ᶠ x in 𝓝[>] (0:ℝ), 0<deriv q x))
    {good : ℝ → Prop} (nearby : ∀ᶠ x in 𝓝[>] (0:ℝ), good x)
    {tol : ℝ} (tp : 0<tol) : ∃ Z : DiskExitLevels p q tol, good Z.c := by
  rcases direction with pos|pos
  · exact exit_of_increasing cp cq p0 q0 esc nearby pos tp
  · obtain ⟨Z,hZ⟩ := exit_of_increasing cq cp q0 p0 (by simpa only [max_comm] using! esc) nearby pos tp
    exact ⟨⟨Z.b,Z.a,Z.c,Z.radial,Z.normal,Z.mark,fun s h l => (Z.before s h l).symm,
      fun s h l => (Z.after s h l).symm,Z.face.elim (fun h => .inr ⟨h.2.1,h.1,h.2.2⟩)
        (fun h => .inl ⟨h.2.1,h.1,h.2.2⟩)⟩,hZ⟩

end
end Trefoil.Tangle
