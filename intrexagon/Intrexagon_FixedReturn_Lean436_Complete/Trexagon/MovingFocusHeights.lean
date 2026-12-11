import TrexagonCompat
import MovingFocusBoundary
import Trefoil.Jets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

theorem cubic_regularization_strictMono {z : ℝ → ℝ} (az : AnalyticAt ℝ z 0)
    (ord : az.order = 3) :
    ∃ e r : ℝ, (e = 1 ∨ e = -1) ∧ 0 < r ∧
      ∀ δ : ℝ, 0 ≤ δ → StrictMonoOn (fun s => e*z s+δ*s) (Icc (-r) r) := by
  obtain ⟨g,ag,nz,agree⟩ := (az.order_eq_nat_iff (n := 3)).mp ord
  let e : ℝ := if 0 < g 0 then 1 else -1
  have unit : e=1 ∨ e= -1 := by dsimp [e]; split <;> simp
  have pos : 0 < e*g 0 := by
    dsimp [e]; split_ifs with hp
    · simpa using! hp
    · simpa using! lt_of_le_of_ne (le_of_not_gt hp) nz
  let coeff (s : ℝ) := e*(3*g s+s*deriv g s)
  have cont : ContinuousAt coeff 0 :=
    continuousAt_const.mul ((continuousAt_const.mul ag.continuousAt).add
        (continuousAt_id.mul ag.deriv.continuousAt))
  have pc : 0 < coeff 0 := by dsimp [coeff]; nlinarith
  have data : ∀ᶠ s in 𝓝 (0:ℝ), AnalyticAt ℝ g s ∧ 0 < coeff s ∧ z s=s^3*g s := by
    filter_upwards [ag.eventually_analyticAt,(tendsto_order.mp cont.tendsto).1 0 pc,agree] with s aa pp eq
    exact ⟨aa,pp,by simpa [smul_eq_mul] using! eq⟩
  obtain ⟨R,Rpos,inside⟩ := Metric.mem_nhds_iff.mp data
  let r := R/2
  have rp : 0 < r := half_pos Rpos
  have localData {s : ℝ} (hs : s ∈ Icc (-r) r) :
      AnalyticAt ℝ g s ∧ 0 < coeff s ∧ z s=s^3*g s := by
    apply inside
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    obtain ⟨lo,hi⟩ := hs
    dsimp [r] at lo hi
    constructor <;> linarith
  refine ⟨e,r,unit,rp,?_⟩
  intro δ δp
  let f (s : ℝ) := e*(s^3*g s)+δ*s
  have derivF {s : ℝ} (hs : s ∈ Icc (-r) r) :
      HasDerivAt f (s^2 * coeff s + δ) s := by
    have fact := (((hasDerivAt_pow 3 s).mul (localData hs).1.differentiableAt.hasDerivAt).const_mul e).add ((hasDerivAt_id s).const_mul δ)
    convert! fact using 1 <;> dsimp [f,coeff] <;> ring
  have bounded (l u : ℝ) (hl : -r ≤ l) (hu : u ≤ r) (sameSide : u ≤ 0 ∨ 0 ≤ l) :
      StrictMonoOn f (Icc l u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => (derivF
      (show s ∈ Icc (-r) r from ⟨hl.trans hs.1,hs.2.trans hu⟩)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hh : s ∈ Icc (-r) r := ⟨hl.trans hs.1.le,hs.2.le.trans hu⟩
    have sn : s ≠ 0 := by rcases sameSide with h|h; exact (hs.2.trans_le h).ne; exact (h.trans_lt hs.1).ne'
    rw [(derivF hh).deriv]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero sn) (localData hh).2.1) δp
  have halfL := bounded (-r) 0 le_rfl rp.le (.inl le_rfl)
  have halfR := bounded 0 r (by linarith) le_rfl (.inr le_rfl)
  have mono := halfL.union halfR (isGreatest_Icc (show -r ≤ 0 by linarith))
    (isLeast_Icc rp.le)
  intro x hx y hy lt
  have cover {s : ℝ} (hs : s ∈ Icc (-r) r) : s ∈ Icc (-r) 0 ∪ Icc 0 r := by
    rcases le_total s 0 with left|right
    · exact Or.inl ⟨hs.1,left⟩
    · exact Or.inr ⟨right,hs.2⟩
  simpa [f,(localData hx).2.2,(localData hy).2.2] using! mono (cover hx) (cover hy) lt

theorem height_parameter (h : C(Time,Time)) (inc : StrictMono h)
    (lo : h 0=0) (hi : h 1=1) :
    ∃ H : Time ≃ₜ Time, ∀ t, H t = h t := by
  have onto (z : Time) : z ∈ range h := intermediate_value_univ 0 1 h.continuous
    (by rw [lo,hi]; exact ⟨bot_le,le_top⟩)
  let E := Equiv.ofBijective h ⟨inc.injective,onto⟩
  have ce : Continuous E := h.continuous
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem straighten_monotone_arc (h k : C(Time,Time)) (p q : C(Time,ℂ))
    (mh : StrictMono h) (mk : StrictMono k) (h₀ : h 0=0) (h₁ : h 1=1)
    (k₀ : k 0=0) (k₁ : k 1=1) (p₀ : p 0=q 0) (p₁ : p 1=q 1)
    (inside : ∀ t : Time, t ≠ 0 → t ≠ 1 → ‖p t‖ < 1 ∧ ‖q t‖ < 1) :
    ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
      (∀ v, (H v).1 = v.1) ∧
      (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
      (∀ s, ∃ t, k t = h s ∧ H ((1,h s),p s) = ((1,k t),q t)) ∧
      (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
      (∀ t x, H ((t,0),x) = ((t,0),x) ∧ H ((t,1),x) = ((t,1),x)) := by
  obtain ⟨A,ae⟩ := height_parameter h mh h₀ h₁
  obtain ⟨B,be⟩ := height_parameter k mk k₀ k₁
  have a₀ := (ae 0).trans h₀
  have a₁ := (ae 1).trans h₁
  have b₀ := (be 0).trans k₀
  have b₁ := (be 1).trans k₁
  let P := p.comp ⟨A.symm,A.symm.continuous⟩
  let Q := q.comp ⟨B.symm,B.symm.continuous⟩
  have left : P 0 = Q 0 := by
    change p (A.symm 0)=q (B.symm 0)
    exact ((congrArg p (A.symm_apply_eq.mpr a₀.symm)).trans p₀).trans
      (congrArg q (B.symm_apply_eq.mpr b₀.symm)).symm
  have right : P 1 = Q 1 := by
    change p (A.symm 1)=q (B.symm 1)
    exact ((congrArg p (A.symm_apply_eq.mpr a₁.symm)).trans p₁).trans
      (congrArg q (B.symm_apply_eq.mpr b₁.symm)).symm
  have agree (z : Time) : P z=Q z ∨ ‖P z‖ < 1 ∧ ‖Q z‖ < 1 := by
    by_cases c : z=0
    · exact Or.inl (c ▸ left)
    by_cases d : z=1
    · exact Or.inl (d ▸ right)
    have nonend (G : Time ≃ₜ Time) (u : G 0=0) (v : G 1=1) :
        G.symm z ≠ 0 ∧ G.symm z ≠ 1 := by
      constructor
      · intro e; exact c ((G.symm_apply_eq.mp e).trans u)
      · intro e; exact d ((G.symm_apply_eq.mp e).trans v)
    exact Or.inr ⟨(inside _ (nonend A a₀ a₁).1 (nonend A a₀ a₁).2).1,
      (inside _ (nonend B b₀ b₁).1 (nonend B b₀ b₁).2).2⟩
  obtain ⟨H,lev,start,move,rim,fixH⟩ := straighten_closed_height_graph P Q agree
  refine ⟨H,lev,start,?_,rim,fun t x => ⟨fixH 0 left t x,fixH 1 right t x⟩⟩
  intro s
  let t := B.symm (h s)
  have target : k t = h s := (be _).symm.trans (B.apply_symm_apply _)
  refine ⟨t,target,?_⟩
  rw [target]
  simpa [P,Q,t,←ae s] using! move 1 (h s)

end Trefoil.MovingFocus
