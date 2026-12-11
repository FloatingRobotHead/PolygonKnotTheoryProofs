import DrawingCrossingGerms
import MatchedTerminalIntervals
import SmoothPlaneOrientation
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Filter Topology GPVPositionedWord MarkedPlane
open scoped ContDiff
noncomputable section
variable {W V : GPVPositionedWord} {sg tg : ℕ→Bool} {D : Drawing W sg} {E : Drawing V tg}
  {r : W.chordLabels ≃ V.chordLabels}

theorem move_center_germ {f g : ℝ → ProjectionPlane} {d : ℝ} :
    (∀ᶠ t in 𝓝 (0:ℝ),f (t+d)=g (t+d)) ↔ f =ᶠ[𝓝 d] g := by
  constructor
  · intro h
    have co : Tendsto (fun x : ℝ => x-d) (𝓝 d) (𝓝 0) := by
      simpa only [sub_self] using ((show Continuous (fun x : ℝ => x-d) by fun_prop).continuousAt (x:=d)).tendsto
    change ∀ᶠ t in 𝓝 d,f t=g t
    simpa only [sub_add_cancel] using co.eventually h
  · intro h
    have co : Tendsto (fun x : ℝ => x+d) (𝓝 0) (𝓝 d) := by
      simpa only [zero_add] using ((show Continuous (fun x : ℝ => x+d) by fun_prop).continuousAt (x:=0)).tendsto
    exact co.eventually h

/-- The new tip has two distinct transverse branches of the same geometric
orientation on both realizations. The incoming branch is already matched. -/
theorem leaf_tip_determinant (C : TreeClock D E r) (k : W.chordLabels)
    (H : AmbientIsotopy ProjectionPlane) (smooth : SmoothEnd H)
    (pos : ∀ x u v, 0 < pullPlaneDet u v →
      0 < pullPlaneDet (fderiv ℝ (H.homeomorph 1) x u) (fderiv ℝ (H.homeomorph 1) x v))
    (ow : W.Ordered) (ov : V.Ordered) (sgn : sg k.val=tg (r k).val)
    (htip : ∀ᶠ t in 𝓝 (chordVisit D k false), H.homeomorph 1 (D.shadow.curve t)=E.shadow.curve (C.f t)) :
    let a := fun t : ℝ => E.shadow.curve (C.f (t+chordVisit D k false))
    let b := fun t : ℝ => H.homeomorph 1 (D.shadow.curve (t+chordVisit D k true))
    let c := fun t : ℝ => E.shadow.curve (C.f (t+chordVisit D k true))
    a 0=b 0 ∧ a 0=c 0 ∧ 0<pullPlaneDet (deriv a 0) (deriv b 0)*pullPlaneDet (deriv a 0) (deriv c 0) := by
  let p := chordVisit D k
  let q := chordVisit E (r k)
  let f (b : Bool) (t : ℝ) := H.homeomorph 1 (D.shadow.curve (t+p b))
  let g (b : Bool) (t : ℝ) := E.shadow.curve (C.f (t+p b))
  let v (b : Bool) := deriv D.shadow.curve (p b)
  let w (b : Bool) := deriv E.shadow.curve (q b)
  let L := fderiv ℝ (H.homeomorph 1) (D.shadow.curve (p false))
  have paired : D.shadow.curve (p false)=D.shadow.curve (p true) := D.shadow.pair _
  have paired' : E.shadow.curve (q false)=E.shadow.curve (q true) := E.shadow.pair _
  have eq : f false =ᶠ[𝓝 (0:ℝ)] g false := (move_center_germ (d:=p false)).mpr htip
  have df (e : Bool) : deriv (f e) 0=L (v e) := by
    change deriv (fun t : ℝ => (fun x => H.homeomorph 1 (D.shadow.curve x)) (t+p e)) 0=_
    rw [deriv_comp_add_const (fun x => H.homeomorph 1 (D.shadow.curve x)) (p e) 0,zero_add]
    have d := ((smooth.1.differentiable (by simp) (D.shadow.curve (p e))).hasFDerivAt.comp_hasDerivAt
      _ (D.shadow.smooth.differentiable (by simp) (p e)).hasDerivAt).deriv
    change deriv (fun x => H.homeomorph 1 (D.shadow.curve x)) (p e)=_ at d
    rw [d]
    cases e
    · rfl
    · change fderiv ℝ (H.homeomorph 1) (D.shadow.curve (p true)) _ = _
      rw [←paired]
  have dg (e : Bool) : deriv (g e) 0=w e := by
    have co : Tendsto (fun t : ℝ => t+p e) (𝓝 0) (𝓝 (p e)) := by
      simpa only [zero_add] using ((show Continuous (fun t : ℝ => t+p e) by fun_prop).continuousAt (x:=0)).tendsto
    have near : g e =ᶠ[𝓝 (0:ℝ)] fun t => E.shadow.curve (t+q e) := by
      filter_upwards [co.eventually (C.germs k e)] with t h
      change C.f (t+p e) = q e+(t+p e-p e) at h
      change E.shadow.curve (C.f (t+p e))=_
      rw [h,add_sub_cancel_right,add_comm]
    rw [near.deriv_eq,deriv_comp_add_const,zero_add]
  have sig := (D.chord_sign ow k).symm.trans (sgn.trans (E.chord_sign ov (r k)))
  change decide (0<pullPlaneDet (v false) (v true))=decide (0<pullPlaneDet (w false) (w true)) at sig
  have orient {x y : ProjectionPlane} (h : 0<pullPlaneDet x y) : 0<pullPlaneDet (L x) (L y) := pos _ _ _ h
  have swap (x y : ProjectionPlane) : pullPlaneDet x y = -pullPlaneDet y x := by unfold pullPlaneDet;ring
  have q0 (b : Bool) : g b 0=E.shadow.curve (q b) := by simp only [g,zero_add,p,q,C.visit]
  change g false 0=f true 0 ∧ g false 0=g true 0 ∧ _
  refine ⟨eq.self_of_nhds.symm.trans (by simpa [f] using congrArg (H.homeomorph 1) paired),
    (q0 false).trans (paired'.trans (q0 true).symm),?_⟩
  change 0<pullPlaneDet (deriv (g false) 0) (deriv (f true) 0)*pullPlaneDet (deriv (g false) 0) (deriv (g true) 0)
  rw [show pullPlaneDet (deriv (g false) 0) (deriv (f true) 0)=pullPlaneDet (L (v false)) (L (v true)) by rw [←eq.deriv_eq,df,df],dg,dg]
  have nz : pullPlaneDet (w false) (w true)≠0 := E.shadow.transverse _
  rcases lt_or_gt_of_ne (show pullPlaneDet (v false) (v true)≠0 from D.shadow.transverse _) with neg|positive
  · have n' : ¬0<pullPlaneDet (w false) (w true) := of_decide_eq_false (by simpa [not_lt_of_gt neg] using sig.symm)
    have inv := orient (x:=v true) (y:=v false) (by rw [swap (v true)];linarith)
    exact mul_pos_of_neg_of_neg (by rw [swap (L (v false))];linarith) (lt_of_le_of_ne (le_of_not_gt n') nz)
  · exact mul_pos (orient positive) (of_decide_eq_true (by simpa [positive] using sig.symm))
end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
