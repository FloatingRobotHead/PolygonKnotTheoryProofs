import TrexagonCompat
import Trefoil.ContactLimits
import TrexagonDirectSectors
import Mathlib.Analysis.Analytic.Linear

namespace Trefoil.DirectSectors
open Set
noncomputable section

variable (K : AnalyticKnot) (L : Space ≃L[ℝ] (Fin 3 → ℝ)) (a : ℝ)

def curveCoordinate (i : Fin 3) (s : ℝ) : ℝ := L (K.curve s - K.curve a) i

theorem analytic_curveCoordinate (i : Fin 3) :
    AnalyticOnNhd ℝ (curveCoordinate K L a i) univ := by
  let P : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  intro s _
  exact (P.analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)

variable {K L a} {d : ℝ}
local notation "X" => curveCoordinate K L a 0
local notation "Y" => curveCoordinate K L a 1
local notation "Z" => curveCoordinate K L a 2

private theorem line_difference (a d x : ℝ) :
    edge (K.curve a) (K.curve d) x - K.curve a = x • (K.curve d-K.curve a) := by
  unfold edge
  module

theorem curve_eq_edge_iff_coordinates
    (axis : L (K.curve d-K.curve a) = ![1,0,0]) (s x : ℝ) :
    K.curve s = edge (K.curve a) (K.curve d) x ↔
      X s=x ∧ Y s=0 ∧ Z s=0 := by
  have line : L (edge (K.curve a) (K.curve d) x-K.curve a) = ![x,0,0] := by
    rw [line_difference, map_smul, axis]
    funext j
    fin_cases j <;> simp
  constructor
  · intro eq
    have p (j : Fin 3) := congrFun line j
    exact ⟨by simpa [curveCoordinate,eq] using! p 0,
      by simpa [curveCoordinate,eq] using! p 1,by simpa [curveCoordinate,eq] using! p 2⟩
  · rintro ⟨ex,ey,ez⟩
    apply sub_left_injective (b:=K.curve a)
    apply L.injective
    rw [line]
    funext j
    fin_cases j <;> assumption

theorem curve_sectors_of_sampling_exclusions
    (axis : L (K.curve d-K.curve a) = ![1,0,0])
    {C B b c : ℝ} (anchor : a∈Ico (0:ℝ) 1) (turn : d<a+1)
    (aC : a<C) (CB : C<B) (Bd : B<d)
    (b0 : 0<b) (bc : b<c) (c1 : c<1)
    (atC : K.curve C=edge (K.curve a) (K.curve d) c)
    (atB : K.curve B=edge (K.curve a) (K.curve d) b)
    (tangent : ∀ s ∈ Ioo a d, ∀ x, K.curve s=edge (K.curve a) (K.curve d) x →
      ∃ v : ℝ, v≠0 ∧ HasDerivAt Y v s ∧ HasDerivAt Z (x*v) s)
    (positiveSpeed : 0 < deriv Y C)
    (color : ℝ → Bool)
    (order : ∀ i∈Ioo a d, ∀ j∈Ioo a d, ∀ u∈Ioo (0:ℝ) 1, ∀ v∈Ioo (0:ℝ) 1,
      K.curve i=edge (K.curve a) (K.curve d) u →
      K.curve j=edge (K.curve a) (K.curve d) v → color i=color j → u<v → i<j)
    (outerSlope : ∀ s, s∈Ioo a C ∨ s∈Ioo B d → Y s≠0 → ¬(b<Z s/Y s ∧ Z s/Y s<c))
    (earlyTop : ∀ s ∈ Ioo a C, ¬(0<Z s-b*Y s ∧ 0<Z s-c*Y s))
    (lateBottom : ∀ s ∈ Ioo B d, ¬(Z s-b*Y s<0 ∧ Z s-c*Y s<0))
    (middleSlope : ∀ s ∈ Ioo C B, 0<Y s → b ≤ Z s/Y s ∧ Z s/Y s ≤ c) :
    SectorConclusion X Y Z a C B d ∧
      ∀ s ∈ Icc a d, (∃ x : ℝ, K.curve s=edge (K.curve a) (K.curve d) x) ↔
        s=a ∨ s=C ∨ s=B ∨ s=d := by
  have coord := curve_eq_edge_iff_coordinates axis
  obtain ⟨xC,yC,zC⟩ := (coord C c).mp atC
  obtain ⟨xB,yB,zB⟩ := (coord B b).mp atB
  have origin := (coord a 0).mp (by simp [edge])
  have terminal := (coord d 1).mp (by simp [edge])
  have line (s : ℝ) (y0 : Y s=0) (z0 : Z s=0) := (coord s (X s)).mpr ⟨rfl,y0,z0⟩
  have marked (s : ℝ) (m : s=a ∨ s=C ∨ s=B ∨ s=d) : Y s=0 ∧ Z s=0 := by
    rcases m with rfl|rfl|rfl|rfl
    · exact origin.2
    · exact ⟨yC,zC⟩
    · exact ⟨yB,zB⟩
    · exact terminal.2
  have actual (s : ℝ) (hs : s∈physicalParameters X Y Z a d) := line s hs.2.1 hs.2.2.1
  have inj : InjOn X (physicalParameters X Y Z a d) := by
    intro i hi j hj eq
    have hit : K.curve i=K.curve j := (actual i hi).trans (eq ▸ (actual j hj).symm)
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (distinct_in_turn K anchor hi.1.1.le h (hj.1.2.trans turn) hit.symm)
    · exact h
    · exact False.elim (distinct_in_turn K anchor hj.1.1.le h (hi.1.2.trans turn) hit)
  have initial := tangent C ⟨aC,CB.trans Bd⟩ c atC
  obtain ⟨v,_,dy,_⟩ := initial
  have sec : SectorConclusion X Y Z a C B d := by
    apply sectors_of_sampling_exclusions (color:=color) aC CB Bd (xB.symm ▸ b0)
      (by rwa [xB,xC]) (xC.symm ▸ c1) (analytic_curveCoordinate _ _ _ _) (analytic_curveCoordinate _ _ _ _)
      marked (fun s hs y z => tangent s hs _ (line s y z))
      ⟨v,dy.deriv ▸ positiveSpeed,dy⟩ inj
      (fun i hi j hj => order i hi.1 j hj.1 _ hi.2.2.2 _ hj.2.2.2 (actual i hi) (actual j hj))
    all_goals simpa only [xB,xC] using! (by first | exact outerSlope | exact earlyTop | exact lateBottom | exact middleSlope)
  refine ⟨sec,fun s hs => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx⟩
    exact (sec.axis s hs).mp ((coord s x).mp hx).2
  · intro h
    obtain ⟨y,z⟩ := marked s h
    exact ⟨_,line s y z⟩

end
end Trefoil.DirectSectors
