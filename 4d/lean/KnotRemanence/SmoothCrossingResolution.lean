module
public import KnotRemanence.DescendingLiftIsotopy
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
namespace KnotRemanence
open Set Topology
open scoped ContDiff
noncomputable section
variable {J : Type*} [Fintype J]

def crossingBump (p : J → ℝ) : ContDiffBump (0 : ℝ) where
  rIn := 1 + ∑ j, |p j|
  rOut := 2 + ∑ j, |p j|
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def smoothCrossingHeight (p height : J → ℝ) (t : ℝ) : ℝ :=
  crossingBump p t * crossingHeight p height t

theorem smoothCrossingHeight_smooth (p height : J → ℝ) :
    ContDiff ℝ ∞ (smoothCrossingHeight p height) := by
  apply (crossingBump p).contDiff.mul
  unfold crossingHeight
  apply ContDiff.sum
  intro j _
  apply contDiff_const.mul
  apply contDiff_prod
  intro k _
  exact (contDiff_id.sub contDiff_const).div_const _

theorem smoothCrossingHeight_at (p height : J → ℝ) (hp : Function.Injective p) (j : J) :
    smoothCrossingHeight p height (p j) = height j := by
  have hj : |p j| ≤ ∑ k : J, |p k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (p k)) (Finset.mem_univ j)
  have hb : crossingBump p (p j) = 1 := (crossingBump p).one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero,crossingBump]
    linarith)
  rw [smoothCrossingHeight,hb,one_mul,crossingHeight_at _ _ hp]

theorem smoothCrossingHeight_outside (p height : J → ℝ) (t : ℝ)
    (ht : 2 + ∑ j, |p j| ≤ |t|) : smoothCrossingHeight p height t = 0 := by
  have hb : crossingBump p t = 0 := (crossingBump p).zero_of_le_dist (by
    simpa [Real.dist_eq,crossingBump] using ht)
  simp [smoothCrossingHeight,hb]

/-- A real amplitude at each crossing. Zero preserves the double point,
positive puts the earlier visit over, negative puts it under. -/
def PlanarPairedCurve.resolutionLift (C : PlanarPairedCurve J) (a : J → ℝ) (t : ℝ) : PullSpace :=
  pullPoint (C.curve t).1 (C.curve t).2
    (smoothCrossingHeight C.endpoints (fun p => if p.2 then -a p.1 else a p.1) t)

theorem PlanarPairedCurve.resolutionLift_continuous (C : PlanarPairedCurve J) (a : J → ℝ) :
    Continuous (C.resolutionLift a) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact C.continuous.fst
  · exact C.continuous.snd
  · exact (smoothCrossingHeight_smooth _ _).continuous

theorem PlanarPairedCurve.resolutionLift_at (C : PlanarPairedCurve J) (a : J → ℝ)
    (j : J) (b : Bool) :
    C.resolutionLift a (C.endpoints (j,b)) 2 = if b then -a j else a j :=
  smoothCrossingHeight_at _ _ C.injective_endpoints (j,b)

theorem PlanarPairedCurve.resolutionLift_fibers (C : PlanarPairedCurve J) (a : J → ℝ)
    {x y : ℝ} :
    C.resolutionLift a x = C.resolutionLift a y ↔ x = y ∨
      ∃ j b, a j = 0 ∧ x = C.endpoints (j,b) ∧ y = C.endpoints (j,!b) := by
  constructor
  · intro he
    by_cases h : x = y
    · exact Or.inl h
    obtain ⟨j,b,hx,hy⟩ := C.complete x y h (congrArg pullProjection he)
    have hz := congrFun he 2
    rw [hx,hy,C.resolutionLift_at,C.resolutionLift_at] at hz
    refine Or.inr ⟨j,b,?_,hx,hy⟩
    cases b <;> simp only [Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at hz <;> linarith
  · rintro (rfl | ⟨j,b,hj,rfl,rfl⟩)
    · rfl
    have hp : C.curve (C.endpoints (j,b)) = C.curve (C.endpoints (j,!b)) := by
      cases b
      · exact C.paired j
      · exact (C.paired j).symm
    funext i
    fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
    · change C.resolutionLift a (C.endpoints (j,b)) 2 =
        C.resolutionLift a (C.endpoints (j,!b)) 2
      rw [C.resolutionLift_at,C.resolutionLift_at,hj]
      simp

theorem PlanarPairedCurve.resolutionLift_injective (C : PlanarPairedCurve J)
    (a : J → ℝ) (ha : ∀ j, a j ≠ 0) : Function.Injective (C.resolutionLift a) := by
  intro x y he
  rcases (C.resolutionLift_fibers a).mp he with he | ⟨j,b,hj,_,_⟩
  · exact he
  · exact (ha j hj).elim

theorem PlanarPairedCurve.proper (C : PlanarPairedCurve J) (hc : IsClosedMap C.curve) :
    IsProperMap C.curve := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨C.continuous,hc,fun y => ?_⟩
  by_cases he : ∃ x, C.curve x = y
  · obtain ⟨x,hx⟩ := he
    apply Set.Finite.isCompact
    apply (Set.finite_singleton x |>.union (Set.finite_range C.endpoints)).subset
    intro z hz
    have hz' : C.curve z = C.curve x := hz.trans hx.symm
    by_cases hzx : z = x
    · exact Or.inl hzx
    · obtain ⟨j,b,hj,_⟩ := C.complete z x hzx hz'
      exact Or.inr ⟨(j,b),hj.symm⟩
  · have hEmpty : C.curve ⁻¹' {y} = ∅ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      exact fun h => he ⟨x,h⟩
    rw [hEmpty]
    exact isCompact_empty

theorem PlanarPairedCurve.resolutionLift_proper (C : PlanarPairedCurve J)
    (hc : IsClosedMap C.curve) (a : J → ℝ) : IsProperMap (C.resolutionLift a) :=
  isProperMap_of_comp_of_t2 (C.resolutionLift_continuous a) pullProjection_continuous (C.proper hc)

theorem PlanarPairedCurve.resolutionLift_embedding (C : PlanarPairedCurve J)
    (hc : IsClosedMap C.curve) (a : J → ℝ) (ha : ∀ j, a j ≠ 0) :
    IsClosedEmbedding (C.resolutionLift a) :=
  .of_continuous_injective_isClosedMap (C.resolutionLift_continuous a)
    (C.resolutionLift_injective a ha) (C.resolutionLift_proper hc a).isClosedMap

end
end KnotRemanence
