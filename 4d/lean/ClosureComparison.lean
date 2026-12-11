import OrientedCut
import Mathlib.Topology.Order.MonotoneContinuity
namespace KnotRemanence.Oriented.Progress.ClosureComparison
open Set Topology OnePoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
abbrev Period := AddCircle (1 : ℝ)

private def change {R S : ℝ} (r : 2 < R) (s : 2 < S) (x : ℝ) : ℝ :=
  if h : x ∈ Ioo (0:ℝ) 1 then longCutClock S ((longCutParameters r).symm ⟨x,h⟩) else x

private theorem change_tick {R S : ℝ} (r : 2 < R) (s : 2 < S) (t : ℝ) :
    change r s (longCutClock R t) = longCutClock S t := by
  have inI := longCutClock_mem r t
  rw [change,dif_pos inI]
  have eq : (⟨longCutClock R t,inI⟩ : Ioo (0:ℝ) 1) = (longCutParameters r) t := rfl
  rw [eq,Equiv.symm_apply_apply]

private theorem change_increasing {R S : ℝ} (r : 2 < R) (s : 2 < S) : StrictMono (change r s) := by
  intro x y xy
  by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> by_cases hy : y ∈ Ioo (0:ℝ) 1
  · rw [change,dif_pos hx,change,dif_pos hy]
    exact longCutClock_strictMono s ((longCutParameters_preserves_endpoint_order r _ _).mpr xy)
  · rw [change,dif_pos hx,change,dif_neg hy]
    have yl : 1 ≤ y := le_of_not_gt (fun h => hy ⟨hx.1.trans xy,h⟩)
    exact (longCutClock_mem s _).2.trans_le yl
  · rw [change,dif_neg hx,change,dif_pos hy]
    have xl : x ≤ 0 := le_of_not_gt (fun h => hx ⟨h,xy.trans hy.2⟩)
    exact xl.trans_lt (longCutClock_mem s _).1
  · rw [change,dif_neg hx,change,dif_neg hy]; exact xy

private theorem change_surjective {R S : ℝ} (r : 2 < R) (s : 2 < S) : Function.Surjective (change r s) := by
  intro x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · let t := (longCutParameters s).symm ⟨x,hx⟩
    exact ⟨longCutClock R t,(change_tick r s t).trans (longCutParameters_clock s _)⟩
  · exact ⟨x,by rw [change,dif_neg hx]⟩

/-- Match different cut clocks and arbitrary cut points on the same oriented circle.
Both the missing point and every finite long parameter have prescribed images. -/
theorem matching_clock (c d : ℝ) {R S : ℝ} (r : 2<R) (s : 2<S) :
    ∃ e : Period ≃ₜ Period, PositiveClock e ∧ e (c : Period) = (d : Period) ∧
      ∀ t : ℝ, e ((c+longCutClock R t : ℝ) : Period) = ((d+longCutClock S t : ℝ) : Period) := by
  have z : change r s 0 = 0 := by simp [change]
  have o : change r s 1 = 1 := by simp [change]
  have m := change_increasing r s
  obtain ⟨u,hu,eval⟩ := clock_of_interval (change r s)
    (m.monotone.continuous_of_surjective (change_surjective r s)) m z o
  let e := ((Homeomorph.addRight (-(c : Period))).trans u).trans (Homeomorph.addRight (d : Period))
  have app (x : Period) : e x = u (x-(c:Period))+(d:Period) := rfl
  obtain ⟨h,inc,per,he⟩ := hu
  refine ⟨e,⟨fun t => h (t-c)+d,fun a b ab => add_lt_add_left (inc (sub_lt_sub_right ab c)) _,?_,?_⟩,?_,?_⟩
  · intro t
    change h (t+1-c)+d = h (t-c)+d+1
    rw [show t+1-c=t-c+1 by ring,per];ring
  · intro t
    rw [app,←AddCircle.coe_sub,he,AddCircle.coe_add]
  · rw [app,sub_self,← AddCircle.coe_zero (p:=(1:ℝ)), eval 0 ⟨le_rfl,zero_lt_one⟩,z]
    simp
  · intro t
    have mem := longCutClock_mem r t
    rw [app,AddCircle.coe_add,add_sub_cancel_left,eval _ ⟨mem.1.le,mem.2⟩,change_tick,AddCircle.coe_add,add_comm]

theorem split_clock (c : ℝ) {R : ℝ} (r : 2 < R) (x : Period) :
    x=(c:Period) ∨ ∃ t : ℝ, x=((c+longCutClock R t : ℝ) : Period) := by
  let τ := AddCircle.equivIco (1:ℝ) 0 (x-(c:Period))
  have hh : τ.val ∈ Ico (0:ℝ) 1 := by simpa [τ] using τ.property
  have eq : (τ.val : Period) = x-(c:Period) := AddCircle.coe_equivIco
  by_cases hz : τ.val=0
  · left; rw [hz,AddCircle.coe_zero] at eq; exact sub_eq_zero.mp eq.symm
  · right
    have hτ : τ.val ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hh.1 (Ne.symm hz),hh.2⟩
    refine ⟨(longCutParameters r).symm ⟨τ.val,hτ⟩,?_⟩
    rw [longCutParameters_clock,AddCircle.coe_add,eq]; abel

/-- Two closure certificates for the same long curve determine a single oriented
knot type in the one-point compactification, with the source circle matched. -/
theorem compatible_compactified {f : ℝ → PullSpace} {K J : Curve}
    (k : ClosesTo f K) (j : ClosesTo f J) :
    ∃ e : Period ≃ₜ Period, PositiveClock e ∧
      AmbientRelated (fun x => (K x : OnePoint PullSpace)) (fun x => (J (e x) : OnePoint PullSpace)) := by
  obtain ⟨c,R,r,H,hc,hf⟩ := k
  obtain ⟨d,S,s,M,md,mf⟩ := j
  obtain ⟨e,pos,cut,clock⟩ := matching_clock c d r s
  refine ⟨e,pos,H.trans M.symm,fun x => ?_⟩
  change (M.homeomorph 1).symm (H.homeomorph 1 _) = _
  apply (M.homeomorph 1).injective
  rw [Homeomorph.apply_symm_apply]
  change H.homeomorph 1 (K x : OnePoint PullSpace) = M.homeomorph 1 (J (e x) : OnePoint PullSpace)
  rcases split_clock c r x with h|⟨t,h⟩
  · rw [h,cut,hc,md]
  · rw [h,clock,hf,mf]

#print axioms matching_clock
#print axioms compatible_compactified
end
end KnotRemanence.Oriented.Progress.ClosureComparison
