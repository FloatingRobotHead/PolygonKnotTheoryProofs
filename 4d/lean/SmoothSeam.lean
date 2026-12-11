import PositiveEnds
import SmoothTransverseGerms
import DiffeomorphicLeafComparison
import MatchedTerminalIntervals
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Oriented.EdgeStrip
open scoped ContDiff
noncomputable section

private def shiftMotion (w : ProjectionPlane) : AmbientIsotopy ProjectionPlane where
  homeomorph t := Homeomorph.addRight ((t:ℝ) • w)
  continuous := by change Continuous (fun z : unitInterval × ProjectionPlane => z.2 + (z.1:ℝ) • w); fun_prop
  continuous_symm := by change Continuous (fun z : unitInterval × ProjectionPlane => z.2 + -((z.1:ℝ) • w)); fun_prop
  start := by ext p <;> simp

private theorem shift_smooth (w : ProjectionPlane) : SmoothEnd (shiftMotion w) := by
  constructor
  · change ContDiff ℝ ∞ (fun x : ProjectionPlane => x + (1:ℝ) • w)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : ProjectionPlane => x + -((1:ℝ) • w))
    fun_prop

private theorem shift_positive (w : ProjectionPlane) : PositiveEnd (shiftMotion w) := by
  intro x u v h
  have eq : ((shiftMotion w).homeomorph 1 : ProjectionPlane → ProjectionPlane) = fun y => y+w := by
    funext y; change y+(1:ℝ) • w = _; simp
  rw [eq]
  have der := ((hasFDerivAt_id (𝕜 := ℝ) x).add_const w).fderiv
  change fderiv ℝ (fun y : ProjectionPlane => y+w) x = ContinuousLinearMap.id ℝ ProjectionPlane at der
  rwa [der]

/-- A single globally smooth plane motion identifies two parametrized smooth
regular arc germs at the seam. The two initial centers may be arbitrary. -/
theorem align_regular_seam (f g : ℝ → ProjectionPlane)
    (fs : ContDiff ℝ ∞ f) (gs : ContDiff ℝ ∞ g) (fu : deriv f 0 ≠ 0) (gu : deriv g 0 ≠ 0) :
    ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧ PositiveEnd H ∧ ∀ᶠ x in 𝓝 (0:ℝ), H.homeomorph 1 (f x) = g x := by
  let F := fun x => f x - f 0
  let G := fun x => g x - g 0
  let n (u : ProjectionPlane) (x : ℝ) := x • turn u
  have nf u : ContDiff ℝ ∞ (n u) := by unfold n; fun_prop
  have fd : HasStrictDerivAt F (deriv f 0) 0 := (fs.hasStrictDerivAt (by simp)).sub_const (f 0)
  have gd : HasStrictDerivAt G (deriv g 0) 0 := (gs.hasStrictDerivAt (by simp)).sub_const (g 0)
  have nd u : HasStrictDerivAt (n u) (turn u) 0 := by
    simpa only [id_eq,one_smul,n] using ((hasStrictDerivAt_id (0:ℝ)).smul_const (turn u))
  have pos {u : ProjectionPlane} (nz : u ≠ 0) : 0 < pullPlaneDet u (turn u) := by
    change 0 < u.1*u.1 - u.2*(-u.2)
    by_contra! h
    exact nz (Prod.ext (by change u.1 = 0; nlinarith [sq_nonneg u.1,sq_nonneg u.2])
      (by change u.2 = 0; nlinarith [sq_nonneg u.1,sq_nonneg u.2]))
  have f0 : F 0=0 := sub_self _
  have g0 : G 0=0 := sub_self _
  obtain ⟨C,_,ctr,first,_,smooth,T,der,det⟩ := smooth_transverse_comparison
    F (n (deriv f 0)) G (n (deriv g 0)) 0 0 _ _ _ _ fd (nd _) gd (nd _)
    (Eventually.of_forall fun _ => (fs.sub contDiff_const).contDiffAt) (Eventually.of_forall fun _ => (nf _).contDiffAt)
    (Eventually.of_forall fun _ => (gs.sub contDiff_const).contDiffAt) (Eventually.of_forall fun _ => (nf _).contDiffAt)
    (by simp [f0,n]) (by simp [g0,n]) (mul_pos (pos fu) (pos gu))
  rw [f0,g0] at ctr
  rw [f0] at smooth der
  obtain ⟨M,ms,mg,mout⟩ := smooth_positive_germ (u := Metric.closedBall 0 1) (Metric.closedBall_mem_nhds _ zero_lt_one) C T ctr der smooth
    (det _ _ (by norm_num [pullPlaneDet]))
  have mp : PositiveEnd M := positive_of_supported ms (isCompact_closedBall 0 1) (fun t x hx => mout t x (Or.inl hx))
  have tend : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [f0] using fd.hasDerivAt.continuousAt.tendsto
  refine ⟨((shiftMotion (-(f 0))).trans M).trans (shiftMotion (g 0)),
    ((shift_smooth _).trans ms).trans (shift_smooth _),
    PositiveEnd.trans ((shift_smooth _).trans ms) (shift_smooth _) (PositiveEnd.trans (shift_smooth _) ms (shift_positive _) mp) (shift_positive _),?_⟩
  filter_upwards [tend.eventually mg,first] with x hx hy
  have eq : M.homeomorph 1 (F x) = G x := hx.trans hy.2
  change M.homeomorph 1 (f x + (1:ℝ) • -(f 0)) + (1:ℝ) • g 0 = g x
  simp only [one_smul,←sub_eq_add_neg]
  exact (congrArg (fun z => z + g 0) eq).trans (sub_add_cancel _ _)

end
end KnotRemanence.MarkedPlane

namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Filter Topology MarkedPlane GPVPositionedWord
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool} {D : Drawing W s} {E : Drawing V t}
    {r : W.chordLabels ≃ V.chordLabels}

/-- The smooth starting match at the based seam of the two actual drawings. -/
theorem seam_motion (C : TreeClock D E r) (seam : ∀ᶠ x in 𝓝 (0:ℝ), C.f x = x) :
    ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧ PositiveEnd H ∧
      ∀ᶠ x in 𝓝 (0:ℝ), H.homeomorph 1 (D.shadow.curve x) = E.shadow.curve (C.f x) := by
  obtain ⟨H,sm,pos,h⟩ := align_regular_seam _ _ D.shadow.smooth E.shadow.smooth (D.shadow.regular _) (E.shadow.regular _)
  refine ⟨H,sm,pos,?_⟩
  filter_upwards [h,seam] with x hx sx
  rwa [sx]

end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
#print axioms KnotRemanence.Oriented.PullValue.Drawing.TreeClock.seam_motion
