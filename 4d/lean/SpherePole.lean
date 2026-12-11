import PuncturedIsotopy
namespace KnotRemanence.Oriented.Progress.ClosureComparison
open Topology OnePoint
noncomputable section

private def coords (a b : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a 3*b 0+a 0*b 3+a 1*b 2-a 2*b 1, a 3*b 1-a 0*b 2+a 1*b 3+a 2*b 0,
    a 3*b 2+a 0*b 1-a 1*b 0+a 2*b 3, a 3*b 3-a 0*b 0-a 1*b 1-a 2*b 2]

private def mulQ (a b : CutSphere) : CutSphere :=
  ⟨coords a.val b.val, by
    calc
      cutSphereSquare _ = cutSphereSquare a.val * cutSphereSquare b.val := by
        simp [cutSphereSquare,coords]
        ring
      _ = 1 := by rw [a.property,b.property,one_mul]⟩

private def barQ (a : CutSphere) : CutSphere :=
  ⟨![-a.val 0,-a.val 1,-a.val 2,a.val 3],by simpa [cutSphereSquare] using a.property⟩

private theorem bar_bar (a : CutSphere) : barQ (barQ a) = a := by
  apply Subtype.ext
  funext i; fin_cases i <;> simp [barQ]

private theorem leftUndo (a b : CutSphere) : mulQ (barQ a) (mulQ a b) = b := by
  apply Subtype.ext
  funext i
  have h := a.property
  unfold cutSphereSquare at h
  fin_cases i <;> simp [mulQ, coords, barQ] <;>
    first | linear_combination b.val 0 * h | linear_combination b.val 1 * h |
      linear_combination b.val 2 * h | linear_combination b.val 3 * h

private theorem north_left (a : CutSphere) : mulQ cutNorth a = a := by
  apply Subtype.ext
  funext i; fin_cases i <;> simp [mulQ,coords,cutNorth]

private theorem north_right (a : CutSphere) : mulQ a cutNorth = a := by
  apply Subtype.ext
  funext i; fin_cases i <;> simp [mulQ,coords,cutNorth]

private theorem bar_north : barQ cutNorth = cutNorth := by
  apply Subtype.ext
  funext i; fin_cases i <;> simp [barQ,cutNorth]

private theorem continuous_bar : Continuous barQ := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro i
  have h (j : Fin 4) : Continuous (fun a : CutSphere => a.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  fin_cases i <;> first | exact (h _).neg | exact h _

private theorem continuous_mul {X : Type*} [TopologicalSpace X] (a b : X → CutSphere)
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => mulQ (a x) (b x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro i
  have h (j : Fin 4) : Continuous (fun x => (a x).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp ha)
  have k (j : Fin 4) : Continuous (fun x => (b x).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp hb)
  fin_cases i <;> simp only [mulQ,coords, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> fun_prop

private def mulLeftQ (a : CutSphere) : CutSphere ≃ₜ CutSphere where
  toFun := mulQ a
  invFun := mulQ (barQ a)
  left_inv := leftUndo a
  right_inv b := by simpa only [bar_bar] using leftUndo (barQ a) b
  continuous_toFun := continuous_mul _ _ continuous_const continuous_id
  continuous_invFun := continuous_mul _ _ continuous_const continuous_id

private def pole (H : AmbientIsotopy (OnePoint PullSpace)) (t : unitInterval) : CutSphere :=
  cutSphereHomeomorph (H.homeomorph t ∞)

private theorem pole_cont (H : AmbientIsotopy (OnePoint PullSpace)) : Continuous (pole H) :=
  cutSphereHomeomorph.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))

/-- Moving stereographic coordinates keep infinity fixed throughout an ambient isotopy.
The correction is the identity at any time at which the original isotopy fixes infinity. -/
def fixPole (H : AmbientIsotopy (OnePoint PullSpace)) : AmbientIsotopy (OnePoint PullSpace) where
  homeomorph t := (((H.homeomorph t).trans cutSphereHomeomorph).trans
    (mulLeftQ (barQ (pole H t)))).trans cutSphereHomeomorph.symm
  continuous := cutSphereHomeomorph.symm.continuous.comp (continuous_mul _ _
    (continuous_bar.comp ((pole_cont H).comp continuous_fst))
    (cutSphereHomeomorph.continuous.comp H.continuous))
  continuous_symm := H.continuous_symm.comp (continuous_fst.prodMk
    (cutSphereHomeomorph.symm.continuous.comp (continuous_mul _ _
      (continuous_bar.comp (continuous_bar.comp ((pole_cont H).comp continuous_fst)))
      (cutSphereHomeomorph.continuous.comp continuous_snd))))
  start := by
    apply Homeomorph.ext; intro x
    change cutSphereHomeomorph.symm (mulQ (barQ (pole H 0))
      (cutSphereHomeomorph (H.homeomorph 0 x))) = x
    unfold pole; rw [H.start]
    change cutSphereHomeomorph.symm (mulQ (barQ cutNorth) (cutSphereHomeomorph x)) = x
    rw [bar_north,north_left,Homeomorph.symm_apply_apply]

theorem fixPole_fixed (H : AmbientIsotopy (OnePoint PullSpace)) (t : unitInterval) :
    (fixPole H).homeomorph t ∞ = ∞ := by
  apply cutSphereHomeomorph.injective
  change cutSphereHomeomorph (cutSphereHomeomorph.symm (mulQ (barQ (pole H t)) (pole H t))) = cutNorth
  rw [Homeomorph.apply_symm_apply]
  simpa only [north_right] using leftUndo (pole H t) cutNorth

theorem fixPole_at (H : AmbientIsotopy (OnePoint PullSpace)) (t : unitInterval)
    (ht : H.homeomorph t ∞ = ∞) (x : OnePoint PullSpace) :
    (fixPole H).homeomorph t x = H.homeomorph t x := by
  change cutSphereHomeomorph.symm (mulQ (barQ (pole H t))
    (cutSphereHomeomorph (H.homeomorph t x))) = _
  have e : pole H t = cutNorth := by unfold pole; rw [ht]; rfl
  rw [e,bar_north,north_left,Homeomorph.symm_apply_apply]

/-- Euclidean descent only needs the endpoint homeomorphism to fix infinity. -/
theorem euclidean_of_endpoint_fixed {Z : Type*} {f g : Z → PullSpace}
    (H : AmbientIsotopy (OnePoint PullSpace)) (p : H.homeomorph 1 ∞ = ∞)
    (h : ∀ x, H.homeomorph 1 (f x : OnePoint PullSpace) = (g x : OnePoint PullSpace)) :
    AmbientRelated f g := by
  refine ⟨restrictFinite (fixPole H) (fixPole_fixed H),fun x => OnePoint.coe_injective ?_⟩
  rw [coe_restrictFinite,fixPole_at H 1 p,h]

#print axioms euclidean_of_endpoint_fixed
end
end KnotRemanence.Oriented.Progress.ClosureComparison
