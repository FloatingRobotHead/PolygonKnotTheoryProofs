module

public import KnotRemanence.GPVChordPullGeometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace KnotRemanence

open Finset
noncomputable section

variable {J : Type*}

section Interpolation
variable [Fintype J]

/-- Interpolate crossing heights at a finite set of distinct parameters. -/
def crossingHeight (p : J → ℝ) (height : J → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ j : J, height j * (∏ k ∈ univ.erase j, (t-p k)/(p j-p k))

theorem crossingHeight_continuous (p height : J → ℝ) : Continuous (crossingHeight p height) := by
  classical
  unfold crossingHeight
  apply continuous_finsetSum
  intro j _
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro k _
  exact (continuous_id.sub continuous_const).div_const _

theorem crossingHeight_at (p height : J → ℝ) (hp : Function.Injective p) (j : J) :
    crossingHeight p height (p j) = height j := by
  classical
  unfold crossingHeight
  rw [Finset.sum_eq_single j]
  · have ht : (∏ k ∈ univ.erase j, (p j-p k)/(p j-p k)) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      exact div_self (sub_ne_zero.mpr (hp.ne (Finset.ne_of_mem_erase hk).symm))
    rw [ht,mul_one]
  · intro i hi hij
    have hk : j ∈ (univ : Finset J).erase i := Finset.mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [Finset.prod_eq_zero hk (by simp),mul_zero]
  · simp

/-- A radius large enough for the cutoff to equal one at every prescribed
parameter, including when the set of parameters is empty. -/
def crossingHeightRadius (p : J → ℝ) : ℝ := 1 + ∑ j : J, |p j|

def compactCrossingHeight (p height : J → ℝ) (t : ℝ) : ℝ :=
  pullWindow (crossingHeightRadius p) t * crossingHeight p height t

theorem compactCrossingHeight_continuous (p height : J → ℝ) :
    Continuous (compactCrossingHeight p height) :=
  (pullWindow_lipschitz _).continuous.mul (crossingHeight_continuous _ _)

theorem compactCrossingHeight_at (p height : J → ℝ) (hp : Function.Injective p) (j : J) :
    compactCrossingHeight p height (p j) = height j := by
  classical
  have hj : |p j| ≤ ∑ k : J, |p k| :=
    Finset.single_le_sum (f := fun k : J => |p k|) (fun k _ => abs_nonneg (p k)) (mem_univ j)
  have hwindow : pullWindow (crossingHeightRadius p) (p j) = 1 := by
    unfold pullWindow crossingHeightRadius
    apply min_eq_left
    apply le_max_of_le_right
    exact le_min (by linarith [neg_le_abs (p j)]) (by linarith [le_abs_self (p j)])
  unfold compactCrossingHeight
  rw [hwindow,one_mul,crossingHeight_at _ _ hp]

theorem compactCrossingHeight_outside (p height : J → ℝ) (t : ℝ)
    (ht : crossingHeightRadius p ≤ |t|) :
    compactCrossingHeight p height t = 0 := by
  simp [compactCrossingHeight,pullWindow_eq_zero _ _ ht]

end Interpolation

/-- A planar immersion certificate lists every projected double point
exactly by its two distinct parameter labels. -/
structure PlanarPairedCurve (J : Type*) where
  curve : ℝ → ℝ × ℝ
  continuous : Continuous curve
  endpoints : J × Bool → ℝ
  injective_endpoints : Function.Injective endpoints
  ordered_endpoints : ∀ j, endpoints (j,false) < endpoints (j,true)
  paired : ∀ j, curve (endpoints (j,false)) = curve (endpoints (j,true))
  complete : ∀ x y, x ≠ y → curve x = curve y →
    ∃ j b, x = endpoints (j,b) ∧ y = endpoints (j,!b)

/-- Heights that realize exactly the prescribed singular crossings and
make every other crossing descending on this planar projection. -/
def PlanarPairedCurve.CompatibleHeights (C : PlanarPairedCurve J)
    (singular : J → Bool) (height : ℝ → ℝ) : Prop :=
  ∀ j, if singular j then height (C.endpoints (j,false)) = height (C.endpoints (j,true))
       else height (C.endpoints (j,true)) < height (C.endpoints (j,false))

theorem PlanarPairedCurve.compatibleHeights_interpolate (C : PlanarPairedCurve J)
    (singular : J → Bool) {h₀ h₁ : ℝ → ℝ}
    (H₀ : C.CompatibleHeights singular h₀) (H₁ : C.CompatibleHeights singular h₁)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    C.CompatibleHeights singular (fun t => (1-s)*h₀ t+s*h₁ t) := by
  intro j
  specialize H₀ j
  specialize H₁ j
  cases hj : singular j
  · simp only [hj,Bool.false_eq_true,ite_false] at H₀ H₁ ⊢
    by_cases hs : s = 0
    · simpa [hs] using H₀
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left H₀.le (sub_nonneg.mpr hs₁))
        (mul_lt_mul_of_pos_left H₁ (lt_of_le_of_ne hs₀ (Ne.symm hs)))
  · simp only [hj,ite_true] at H₀ H₁ ⊢
    rw [H₀,H₁]

theorem PlanarPairedCurve.compatibleHeights_equal_iff (C : PlanarPairedCurve J)
    (singular : J → Bool) {height : ℝ → ℝ} (H : C.CompatibleHeights singular height)
    {x y : ℝ} (hne : x ≠ y) (hxy : C.curve x = C.curve y) :
    height x = height y ↔
      ∃ j b, singular j = true ∧ x = C.endpoints (j,b) ∧ y = C.endpoints (j,!b) := by
  obtain ⟨j,b,hx,hy⟩ := C.complete x y hne hxy
  constructor
  · intro he
    refine ⟨j,b,?_,hx,hy⟩
    specialize H j
    cases hj : singular j
    · simp only [hj,Bool.false_eq_true,ite_false] at H
      rw [hx,hy] at he
      cases b
      · exact (H.ne he.symm).elim
      · exact (H.ne he).elim
    · rfl
  · rintro ⟨k,a,hk,rx,ry⟩
    have h := H k
    simp only [hk,ite_true] at h
    rw [rx,ry]
    cases a
    · exact h
    · exact h.symm

variable [Fintype J]

/-- Both visits to a singular crossing have height zero. For other
crossings the earlier visit is higher in a descending lift. -/
def descendingCrossingHeight (singular : J → Bool) (p : J × Bool) : ℝ :=
  if singular p.1 then 0 else if p.2 then -1 else 1

def PlanarPairedCurve.descendingLift (C : PlanarPairedCurve J) (singular : J → Bool)
    (t : ℝ) : PullSpace :=
  pullPoint (C.curve t).1 (C.curve t).2
    (compactCrossingHeight C.endpoints (descendingCrossingHeight singular) t)

theorem PlanarPairedCurve.descendingLift_continuous (C : PlanarPairedCurve J)
    (singular : J → Bool) : Continuous (C.descendingLift singular) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact C.continuous.fst
  · exact C.continuous.snd
  · exact compactCrossingHeight_continuous _ _

theorem PlanarPairedCurve.descendingLift_projects (C : PlanarPairedCurve J)
    (singular : J → Bool) (t : ℝ) :
    pullProjection (C.descendingLift singular t) = C.curve t := rfl

theorem PlanarPairedCurve.descendingLift_height_at (C : PlanarPairedCurve J)
    (singular : J → Bool) (j : J) (b : Bool) :
    C.descendingLift singular (C.endpoints (j,b)) 2 = descendingCrossingHeight singular (j,b) :=
  compactCrossingHeight_at _ _ C.injective_endpoints (j,b)

theorem PlanarPairedCurve.earlier_visit_over (C : PlanarPairedCurve J) (singular : J → Bool)
    (j : J) (h : singular j = false) :
    C.descendingLift singular (C.endpoints (j,true)) 2 <
      C.descendingLift singular (C.endpoints (j,false)) 2 := by
  rw [C.descendingLift_height_at,C.descendingLift_height_at]
  norm_num [descendingCrossingHeight,h]

theorem PlanarPairedCurve.descendingLift_preserves_singular_pairs (C : PlanarPairedCurve J)
    (singular : J → Bool) (j : J) (h : singular j = true) :
    C.descendingLift singular (C.endpoints (j,false)) =
      C.descendingLift singular (C.endpoints (j,true)) := by
  funext i
  fin_cases i
  · exact congrArg Prod.fst (C.paired j)
  · exact congrArg Prod.snd (C.paired j)
  · change C.descendingLift singular (C.endpoints (j,false)) 2 =
      C.descendingLift singular (C.endpoints (j,true)) 2
    rw [C.descendingLift_height_at,C.descendingLift_height_at]
    simp [descendingCrossingHeight,h]

theorem PlanarPairedCurve.descendingLift_compatible (C : PlanarPairedCurve J)
    (singular : J → Bool) :
    C.CompatibleHeights singular (fun t => C.descendingLift singular t 2) := by
  intro j
  cases h : singular j
  · simpa [h] using C.earlier_visit_over singular j h
  · simpa [h] using congrFun (C.descendingLift_preserves_singular_pairs singular j h) 2

/-- A lift leaves the planar tails untouched outside the interpolation window. -/
theorem PlanarPairedCurve.descendingLift_agrees_on_tails (C : PlanarPairedCurve J)
    (singular : J → Bool) (t : ℝ) (ht : crossingHeightRadius C.endpoints ≤ |t|) :
    C.descendingLift singular t = pullPoint (C.curve t).1 (C.curve t).2 0 := by
  rw [descendingLift,compactCrossingHeight_outside _ _ _ ht]

/-- The lift has precisely the specified spatial double points. All other
projected pairs are separated by their heights. -/
theorem PlanarPairedCurve.descendingLift_only_singular (C : PlanarPairedCurve J)
    (singular : J → Bool) {x y : ℝ} (hne : x ≠ y)
    (he : C.descendingLift singular x = C.descendingLift singular y) :
    ∃ j b, singular j = true ∧ x = C.endpoints (j,b) ∧ y = C.endpoints (j,!b) := by
  obtain ⟨j,b,hx,hy⟩ := C.complete x y hne (congrArg pullProjection he)
  refine ⟨j,b,?_ ,hx,hy⟩
  cases h : singular j
  · have hz := congrFun he 2
    rw [hx,hy,C.descendingLift_height_at,C.descendingLift_height_at] at hz
    cases b <;> norm_num [descendingCrossingHeight,h] at hz
  · rfl

end
end KnotRemanence
