import TrexagonCompat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic

namespace Trefoil
open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Time := Set.Icc (0 : ℝ) 1

structure AnalyticKnot where
  curve : ℝ → Space
  periodic : Function.Periodic curve 1
  analytic : AnalyticOnNhd ℝ curve univ
  regular : ∀ t, deriv curve t ≠ 0
  embedded : Set.InjOn curve (Ico 0 1)

def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

noncomputable def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0:ℝ)])

noncomputable def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2+Real.cos (3*t))*Real.cos (2*t),
    (2+Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

def IsUnknot (S : Set Space) : Prop := AmbientIsotopic S roundCircle

noncomputable def edge (p q : Space) (s : ℝ) := (1-s) • p + s • q

noncomputable def polygonMap (v : Fin 6 → Space) (a : Fin 6 × Ico (0:ℝ) 1) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

def HasTrefoilHexagon (K : AnalyticKnot) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
    Function.Injective (polygonMap (K.curve ∘ t)) ∧
    ∃ m : Bool, AmbientIsotopic (range (polygonMap (K.curve ∘ t))) (torusTrefoil m)

def MainClaim : Prop :=
  ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) → HasTrefoilHexagon K

noncomputable def shortcut (K : AnalyticKnot) (a t : ℝ) : Set Space :=
  K.curve '' Icc a t ∪ edge (K.curve t) (K.curve a) '' Icc 0 1

def contact (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∃ u ∈ Ioo a t, ∃ z ∈ Ioo (0:ℝ) 1, K.curve u = edge (K.curve a) (K.curve t) z

def regularTimes (K : AnalyticKnot) (a : ℝ) (p : Prop) : Set ℝ :=
  {t | t ∈ Ioo a (a+1) ∧ ¬ contact K a t ∧ (IsUnknot (shortcut K a t) ↔ p)}

structure Sweep (K : AnalyticKnot) where
  anchor : ℝ
  n : Nat
  time : Fin (n+1) → ℝ
  inTurn : ∀ i, anchor < time i ∧ time i < anchor + 1
  ordered : StrictMono time
  regularSamples : ∀ i, ¬ contact K anchor (time i)
  isolated : ∀ i : Fin n, {r ∈ Ioo (time i.castSucc) (time i.succ) | contact K anchor r}.Subsingleton
  initial : IsUnknot (shortcut K anchor (time 0))
  terminal : IsUnknot (shortcut K anchor (time (Fin.last n))) ↔ IsUnknot (range K.curve)

theorem first_loss {n : Nat} (P : Fin (n+1) → Prop) (start : P 0)
    (finish : ¬ P (Fin.last n)) : ∃ i : Fin n, P i.castSucc ∧ ¬ P i.succ := by
  classical
  by_contra h
  push_neg at h
  have all : ∀ j, P j := Fin.induction start (fun i prev => h i prev)
  exact finish (all _)

theorem main_of_local_geometry
    (sweeps : ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) → Nonempty (Sweep K))
    (transition : ∀ (K : AnalyticKnot), ¬ IsUnknot (range K.curve) →
      ∀ (s : Sweep K) (i : Fin s.n),
      IsUnknot (shortcut K s.anchor (s.time i.castSucc)) →
      ¬ IsUnknot (shortcut K s.anchor (s.time i.succ)) → HasTrefoilHexagon K) :
    MainClaim := by
  intro K hK
  obtain ⟨s⟩ := sweeps K hK
  obtain ⟨i, h₀, h₁⟩ := first_loss (fun j => IsUnknot (shortcut K s.anchor (s.time j)))
    s.initial (fun h => hK (s.terminal.mp h))
  exact transition K hK s i h₀ h₁

end Trefoil
