import DetectionEndpoints
namespace KnotRemanence.Oriented.Progress
open Set Topology OnePoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- An orientation-sensitive closure certificate. Every finite long parameter is
matched in increasing order, and its common endpoint at infinity is matched too. -/
def ClosesTo (f : ℝ → PullSpace) (K : Curve) : Prop :=
  ∃ (c R : ℝ), 2 < R ∧ ∃ H : AmbientIsotopy (OnePoint PullSpace),
    H.homeomorph 1 ((K (c : AddCircle (1:ℝ)) : PullSpace) : OnePoint PullSpace) = ∞ ∧
    ∀ t : ℝ, H.homeomorph 1 (K ((c+longCutClock R t : ℝ) : AddCircle (1:ℝ)) : OnePoint PullSpace) =
      (f t : OnePoint PullSpace)

theorem ClosesTo.of_long_motion {f g : ℝ → PullSpace} {K : Curve}
    (h : ClosesTo f K) (motion : AmbientRelated f g) : ClosesTo g K := by
  obtain ⟨c,R,hR,H,hi,h⟩ := h
  obtain ⟨M,hM⟩ := motion
  refine ⟨c,R,hR,H.trans M.onePoint,?_,?_⟩
  · change M.onePoint.homeomorph 1 (H.homeomorph 1 _) = _
    rw [hi]; rfl
  · intro t
    change M.onePoint.homeomorph 1 (H.homeomorph 1 _) = _
    rw [h]; exact congrArg (fun p : PullSpace => (p : OnePoint PullSpace)) (hM t)

theorem closedSource_periodic_coe {Y : Type*} (f : ℝ → Y) (hp : Function.Periodic f 1)
    (t : ℝ) : closedSource 1 0 f (t : AddCircle (1:ℝ)) = f t := by
  have h := hp.lift_coe t
  change f _ = f t
  rw [← hp.lift_coe ((AddCircle.equivIco (1:ℝ) 0 (t : AddCircle (1:ℝ))).val)]
  rw [AddCircle.coe_equivIco]
  exact h

theorem polygon_cut_closes {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    {P : CyclicPolygon I Point3} {a : I} {N : Point3} {j : Fin 3}
    (cut : PolygonLongCut P a N j) (hj : N j ≠ 0) :
    ClosesTo (cut.arc.long cut.coneBound) (closedSource 1 0 (P.periodicParam a)) := by
  let F := (axialLongFrame N j).trans cut.frame
  let M := F.trans (cutTranslation (-(cut.frame.homeomorph 1 (P.axialParam a N j cut.cut))))
  have moved (s : ℝ) : M.homeomorph 1 (P.periodicParam a (cut.cut+s)) = cut.arc.curve s := by
    rw [cut.source]
    change cut.frame.homeomorph 1 ((axialLongFrame N j).homeomorph 1 _) +
      ((1:unitInterval):ℝ) • (-(cut.frame.homeomorph 1 _)) = _
    rw [axialLongFrame_linear hj]
    simp [PolygonLongCut.frame,CyclicPolygon.axialParam,sub_eq_add_neg]
  let H := M.onePoint.trans (cutAmbientIsotopy cut.coneBound)
  refine ⟨cut.cut,cut.arc.radius,cut.arc.radius_gt,H,?_,?_⟩
  · rw [closedSource_periodic_coe _ (P.periodicParam_periodic a)]
    change (cutAmbientIsotopy cut.coneBound).homeomorph 1 ((M.homeomorph 1 (P.periodicParam a cut.cut) : PullSpace) : OnePoint PullSpace) = ∞
    rw [show M.homeomorph 1 (P.periodicParam a cut.cut) = 0 by simpa [cut.arc.at_zero] using moved 0]
    exact cutAmbient_origin _
  · intro t
    rw [closedSource_periodic_coe _ (P.periodicParam_periodic a)]
    change (cutAmbientIsotopy cut.coneBound).homeomorph 1 ((M.homeomorph 1 (P.periodicParam a (cut.cut+longCutClock cut.arc.radius t)) : PullSpace) : OnePoint PullSpace) = (cut.arc.long cut.coneBound t : OnePoint PullSpace)
    rw [moved]
    exact cutAmbient_finite _ (cut.arc.nonzero (longCutClock_mem cut.arc.radius_gt t))

#print axioms polygon_cut_closes
end
end KnotRemanence.Oriented.Progress
