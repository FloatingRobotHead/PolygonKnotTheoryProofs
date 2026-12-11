module

public import KnotRemanence


@[expose] public section
namespace KnotRemanence
namespace OneHole
open Set Topology
open scoped ContDiff
noncomputable section

/-- One smooth periodic knot shadow with all its transverse double points
listed exactly once. The marked crossings switch independently. A height
function at each cube vertex realizes that over/under assignment. -/
structure ClosedCrossingCube (m : ℕ) where
  count : ℕ
  shadow : ℝ → ProjectionPlane
  periodic : Function.Periodic shadow 1
  smooth : ContDiff ℝ ∞ shadow
  regular : ∀ t, deriv shadow t ≠ 0
  visit : Fin count × Bool → ℝ
  inPeriod : ∀ a, visit a ∈ Ico 0 1
  distinctVisits : Function.Injective visit
  paired : ∀ j, shadow (visit (j, false)) = shadow (visit (j, true))
  transverse : ∀ j,
    pullPlaneDet (deriv shadow (visit (j, false))) (deriv shadow (visit (j, true))) ≠ 0
  complete : ∀ s ∈ Ico 0 1, ∀ t ∈ Ico 0 1, s ≠ t → shadow s = shadow t →
    ∃ j e, s = visit (j, e) ∧ t = visit (j, !e)
  mark : Fin m ↪ Fin count
  height : Cube m → ℝ → ℝ
  heightPeriodic : ∀ b, Function.Periodic (height b) 1
  heightSmooth : ∀ b, ContDiff ℝ ∞ (height b)
  switched : ∀ b i,
    if b i then height b (visit (mark i, true)) < height b (visit (mark i, false))
    else height b (visit (mark i, false)) < height b (visit (mark i, true))
  fixedOver : Fin count → Bool
  fixed : ∀ b j, j ∉ range mark →
    if fixedOver j then height b (visit (j, true)) < height b (visit (j, false))
    else height b (visit (j, false)) < height b (visit (j, true))

def ClosedCrossingCube.trace {m : ℕ} (C : ClosedCrossingCube m) (b : Cube m) : Set Point3 :=
  range (fun t => pullPoint (C.shadow t).1 (C.shadow t).2 (C.height b t))

def roundUnknot : Set Point3 := range (fun t : ℝ => pullPoint (Real.cos t) (Real.sin t) 0)

def closedResolutionSystem (d : ℕ) : ResolutionSystem (Set Point3) (ClosedCrossingCube (d+1)) d where
  unknot := roundUnknot
  resolve := ClosedCrossingCube.trace

/-- The alternating (d+1)-crossing difference vanishes on each smooth
closed diagram with d+1 marked crossings and all other crossings fixed. -/
abbrev FiniteTypeOnClosedDiagrams {G : Type*} [AddCommGroup G] (d : ℕ)
    (v : Set Point3 → G) := HasOrder (closedResolutionSystem d) v


end
end OneHole
end KnotRemanence
