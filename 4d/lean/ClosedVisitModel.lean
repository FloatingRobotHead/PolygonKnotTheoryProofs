import OrientedCut
namespace KnotRemanence.Oriented.PullValue
open Set
open scoped ContDiff
noncomputable section
structure ClosedVisitModel {A : Type*} (B : DiagramData A) (K : Curve) where
  f : ℝ → PullSpace
  periodic : Function.Periodic f 1
  smooth : ContDiff ℝ ∞ f
  regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0
  visit : {b : A // B.present b = true} × Bool → ℝ
  inside : ∀ i, visit i ∈ Ico (0:ℝ) 1
  distinct : Function.Injective visit
  before : ∀ i j, B.before (i.1.val,i.2) (j.1.val,j.2) = true ↔ visit i < visit j
  pair : ∀ i, pullProjection (f (visit (i,false))) = pullProjection (f (visit (i,true)))
  nonzero : ∀ i, pullPlaneDet (deriv (pullProjection ∘ f) (visit (i,false)))
    (deriv (pullProjection ∘ f) (visit (i,true))) ≠ 0
  direction : ∀ i, B.direction i.val = decide (0 < f (visit (i,false)) 2-f (visit (i,true)) 2)
  sign : ∀ i, B.sign i.val = decide (0 < (f (visit (i,false)) 2-f (visit (i,true)) 2) *
    pullPlaneDet (deriv (pullProjection ∘ f) (visit (i,false)))
      (deriv (pullProjection ∘ f) (visit (i,true))))
  complete : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≠ t →
    pullProjection (f s) = pullProjection (f t) → ∃ i e, s=visit (i,e) ∧ t=visit (i,!e)
  embedding : Set.InjOn f (Ico (0:ℝ) 1)
  same : SameOrientedType (closedSource 1 0 f) K
end
end KnotRemanence.Oriented.PullValue
