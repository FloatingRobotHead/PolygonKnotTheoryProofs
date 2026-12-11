import TrexagonCompat
import Trefoil.Representatives

namespace Trefoil.Diagram
open Cone Set
set_option maxHeartbeats 750000

def screen (x : Space) : ℝ × ℝ := (x 0-x 2,x 1)
noncomputable def strand (i : Fin 6) (s : ℝ) :=
  edge (toSpace (outer₁ 1 i)) (toSpace (outer₁ 1 (i+1))) s

private theorem view0 (s : ℝ) : screen (strand 0 s) =
    ((0 : ℝ) + (-14)*s,(0 : ℝ) + (-4)*s) := by
  change ((1-s)*(0)+s*(2)-((1-s)*(0)+s*(16)),(1-s)*(0)+s*(-4)) = _
  congr 1 <;> ring

private theorem height0 (s : ℝ) : strand 0 s 2 = (0 : ℝ) + (16)*s := by
  change (1-s)*(0)+s*(16) = _
  ring

private theorem view1 (s : ℝ) : screen (strand 1 s) =
    ((-14 : ℝ) + (-65)*s,(-4 : ℝ) + (-5)*s) := by
  change ((1-s)*(2)+s*(2)-((1-s)*(16)+s*(81)),(1-s)*(-4)+s*(-9)) = _
  congr 1 <;> ring

private theorem height1 (s : ℝ) : strand 1 s 2 = (16 : ℝ) + (65)*s := by
  change (1-s)*(16)+s*(81) = _
  ring

private theorem view2 (s : ℝ) : screen (strand 2 s) =
    ((-79 : ℝ) + (80)*s,(-9 : ℝ) + (9)*s) := by
  change ((1-s)*(2)+s*(1)-((1-s)*(81)+s*(0)),(1-s)*(-9)+s*(0)) = _
  congr 1 <;> ring

private theorem height2 (s : ℝ) : strand 2 s 2 = (81 : ℝ) + (-81)*s := by
  change (1-s)*(81)+s*(0) = _
  ring

private theorem view3 (s : ℝ) : screen (strand 3 s) =
    ((1 : ℝ) + (-8)*s,(0 : ℝ) + (-4)*s) := by
  change ((1-s)*(1)+s*(1)-((1-s)*(0)+s*(16/(3-1))),(1-s)*(0)+s*(-4)) = _
  congr 1 <;> ring

private theorem height3 (s : ℝ) : strand 3 s 2 = (0 : ℝ) + (8)*s := by
  change (1-s)*(0)+s*(16/(3-1)) = _
  ring

private theorem view4 (s : ℝ) : screen (strand 4 s) =
    ((-7 : ℝ) + (-45)*s,(-4 : ℝ) + (4)*s) := by
  change ((1-s)*(1)+s*(3)-((1-s)*(16/(3-1))+s*(55)),(1-s)*(-4)+s*(0)) = _
  congr 1 <;> ring

private theorem height4 (s : ℝ) : strand 4 s 2 = (8 : ℝ) + (47)*s := by
  change (1-s)*(16/(3-1))+s*(55) = _
  ring

private theorem view5 (s : ℝ) : screen (strand 5 s) =
    ((-52 : ℝ) + (52)*s,(0 : ℝ) + (0)*s) := by
  change ((1-s)*(3)+s*(0)-((1-s)*(55)+s*(0)),(1-s)*(0)+s*(0)) = _
  congr 1 <;> ring

private theorem height5 (s : ℝ) : strand 5 s 2 = (55 : ℝ) + (-55)*s := by
  change (1-s)*(55)+s*(0) = _
  ring

def listed (i j : Fin 6) (s t : ℝ) : Prop :=
  (i=0 ∧ j=2 ∧ s=9/194 ∧ t=95/97) ∨
  (i=0 ∧ j=4 ∧ s=52/59 ∧ t=7/59) ∨
  (i=2 ∧ j=4 ∧ s=513/725 ∧ t=248/725)

theorem exact_double_points (i j : Fin 6) (ij : i < j) {s t : ℝ}
    (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) :
    screen (strand i s) = screen (strand j t) ↔ listed i j s t := by
  obtain ⟨hs₀,hs₁⟩ := hs
  obtain ⟨ht₀,ht₁⟩ := ht
  fin_cases i <;> fin_cases j <;> norm_num at ij
  · change screen (strand 0 s) = screen (strand 1 t) ↔ listed 0 1 s t
    rw [view0,view1,Prod.mk.injEq]
    simp only [listed,show (0:Fin 6) ≠ 2 by decide,show (1:Fin 6) ≠ 2 by decide,show (1:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 0 s) = screen (strand 2 t) ↔ listed 0 2 s t
    rw [view0,view2,Prod.mk.injEq]
    simp only [listed,show (0:Fin 6) ≠ 2 by decide,show (2:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  · change screen (strand 0 s) = screen (strand 3 t) ↔ listed 0 3 s t
    rw [view0,view3,Prod.mk.injEq]
    simp only [listed,show (0:Fin 6) ≠ 2 by decide,show (3:Fin 6) ≠ 2 by decide,show (3:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 0 s) = screen (strand 4 t) ↔ listed 0 4 s t
    rw [view0,view4,Prod.mk.injEq]
    simp only [listed,show (0:Fin 6) ≠ 2 by decide,show (4:Fin 6) ≠ 2 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  · change screen (strand 0 s) = screen (strand 5 t) ↔ listed 0 5 s t
    rw [view0,view5,Prod.mk.injEq]
    simp only [listed,show (0:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 1 s) = screen (strand 2 t) ↔ listed 1 2 s t
    rw [view1,view2,Prod.mk.injEq]
    simp only [listed,show (1:Fin 6) ≠ 0 by decide,show (1:Fin 6) ≠ 2 by decide,show (2:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 1 s) = screen (strand 3 t) ↔ listed 1 3 s t
    rw [view1,view3,Prod.mk.injEq]
    simp only [listed,show (1:Fin 6) ≠ 0 by decide,show (1:Fin 6) ≠ 2 by decide,show (3:Fin 6) ≠ 2 by decide,show (3:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 1 s) = screen (strand 4 t) ↔ listed 1 4 s t
    rw [view1,view4,Prod.mk.injEq]
    simp only [listed,show (1:Fin 6) ≠ 0 by decide,show (1:Fin 6) ≠ 2 by decide,show (4:Fin 6) ≠ 2 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 1 s) = screen (strand 5 t) ↔ listed 1 5 s t
    rw [view1,view5,Prod.mk.injEq]
    simp only [listed,show (1:Fin 6) ≠ 0 by decide,show (1:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 2 s) = screen (strand 3 t) ↔ listed 2 3 s t
    rw [view2,view3,Prod.mk.injEq]
    simp only [listed,show (2:Fin 6) ≠ 0 by decide,show (3:Fin 6) ≠ 2 by decide,show (3:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 2 s) = screen (strand 4 t) ↔ listed 2 4 s t
    rw [view2,view4,Prod.mk.injEq]
    simp only [listed,show (2:Fin 6) ≠ 0 by decide,show (4:Fin 6) ≠ 2 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  · change screen (strand 2 s) = screen (strand 5 t) ↔ listed 2 5 s t
    rw [view2,view5,Prod.mk.injEq]
    simp only [listed,show (2:Fin 6) ≠ 0 by decide,show (5:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 3 s) = screen (strand 4 t) ↔ listed 3 4 s t
    rw [view3,view4,Prod.mk.injEq]
    simp only [listed,show (3:Fin 6) ≠ 0 by decide,show (3:Fin 6) ≠ 2 by decide,show (4:Fin 6) ≠ 2 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 3 s) = screen (strand 5 t) ↔ listed 3 5 s t
    rw [view3,view5,Prod.mk.injEq]
    simp only [listed,show (3:Fin 6) ≠ 0 by decide,show (3:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith
  · change screen (strand 4 s) = screen (strand 5 t) ↔ listed 4 5 s t
    rw [view4,view5,Prod.mk.injEq]
    simp only [listed,show (4:Fin 6) ≠ 0 by decide,show (4:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 2 by decide,show (5:Fin 6) ≠ 4 by decide,not_false_eq_true,true_and,false_and,or_false,false_or,and_true,iff_false,eq_self]
    rintro ⟨h,k⟩; linarith

theorem edge_screen_injective (i : Fin 6) : Function.Injective (fun s => screen (strand i s)) := by
  intro s t h
  fin_cases i
  · change screen (strand 0 s) = screen (strand 0 t) at h
    rw [view0,view0,Prod.mk.injEq] at h
    linarith only [h.1,h.2]
  · change screen (strand 1 s) = screen (strand 1 t) at h
    rw [view1,view1,Prod.mk.injEq] at h
    linarith only [h.1,h.2]
  · change screen (strand 2 s) = screen (strand 2 t) at h
    rw [view2,view2,Prod.mk.injEq] at h
    linarith only [h.1,h.2]
  · change screen (strand 3 s) = screen (strand 3 t) at h
    rw [view3,view3,Prod.mk.injEq] at h
    linarith only [h.1,h.2]
  · change screen (strand 4 s) = screen (strand 4 t) at h
    rw [view4,view4,Prod.mk.injEq] at h
    linarith only [h.1,h.2]
  · change screen (strand 5 s) = screen (strand 5 t) at h
    rw [view5,view5,Prod.mk.injEq] at h
    linarith only [h.1,h.2]

theorem heights_and_order :
    strand 0 (9/194) 2 - strand 2 (95/97) 2 = -90/97 ∧
    strand 0 (52/59) 2 - strand 4 (7/59) 2 = 31/59 ∧
    strand 2 (513/725) 2 - strand 4 (248/725) 2 = -284/725 ∧
    (9/194 : ℝ)<52/59 ∧ (513/725 : ℝ)<95/97 ∧ (7/59 : ℝ)<248/725 := by
  norm_num [height0,height2,height4]

def angularDet (a b : ℝ × ℝ) := (a.1+11)*(b.2+2) - (a.2+2)*(b.1+11)

theorem clockwise (i : Fin 6) {s t : ℝ} (st : s<t) :
    angularDet (screen (strand i s)) (screen (strand i t)) < 0 := by
  fin_cases i
  · change angularDet (screen (strand 0 s)) (screen (strand 0 t)) < 0
    rw [view0,view0]
    dsimp [angularDet]
    nlinarith only [st]
  · change angularDet (screen (strand 1 s)) (screen (strand 1 t)) < 0
    rw [view1,view1]
    dsimp [angularDet]
    nlinarith only [st]
  · change angularDet (screen (strand 2 s)) (screen (strand 2 t)) < 0
    rw [view2,view2]
    dsimp [angularDet]
    nlinarith only [st]
  · change angularDet (screen (strand 3 s)) (screen (strand 3 t)) < 0
    rw [view3,view3]
    dsimp [angularDet]
    nlinarith only [st]
  · change angularDet (screen (strand 4 s)) (screen (strand 4 t)) < 0
    rw [view4,view4]
    dsimp [angularDet]
    nlinarith only [st]
  · change angularDet (screen (strand 5 s)) (screen (strand 5 t)) < 0
    rw [view5,view5]
    dsimp [angularDet]
    nlinarith only [st]

theorem positive_ray (i : Fin 6) {s : ℝ} (hs : s ∈ Ico 0 1) :
    ((screen (strand i s)).2 = -2 ∧ -11 < (screen (strand i s)).1) ↔
      (i=0 ∧ s=1/2) ∨ (i=3 ∧ s=1/2) := by
  obtain ⟨h₀,h₁⟩ := hs
  fin_cases i
  · change ((screen (strand 0 s)).2 = -2 ∧ -11 < (screen (strand 0 s)).1) ↔
      ((0:Fin 6)=0 ∧ s=1/2) ∨ ((0:Fin 6)=3 ∧ s=1/2)
    rw [view0]
    norm_num [show (0:Fin 6) ≠ 3 by decide]
    constructor
    · rintro ⟨h,_⟩; linarith
    · rintro rfl; norm_num
  · change ((screen (strand 1 s)).2 = -2 ∧ -11 < (screen (strand 1 s)).1) ↔
      ((1:Fin 6)=0 ∧ s=1/2) ∨ ((1:Fin 6)=3 ∧ s=1/2)
    rw [view1]
    simp only [show (1:Fin 6) ≠ 0 by decide,show (1:Fin 6) ≠ 3 by decide,false_and,or_self,iff_false,not_false_eq_true]
    rintro ⟨h,k⟩; linarith
  · change ((screen (strand 2 s)).2 = -2 ∧ -11 < (screen (strand 2 s)).1) ↔
      ((2:Fin 6)=0 ∧ s=1/2) ∨ ((2:Fin 6)=3 ∧ s=1/2)
    rw [view2]
    simp only [show (2:Fin 6) ≠ 0 by decide,show (2:Fin 6) ≠ 3 by decide,false_and,or_self,iff_false,not_false_eq_true]
    rintro ⟨h,k⟩; linarith
  · change ((screen (strand 3 s)).2 = -2 ∧ -11 < (screen (strand 3 s)).1) ↔
      ((3:Fin 6)=0 ∧ s=1/2) ∨ ((3:Fin 6)=3 ∧ s=1/2)
    rw [view3]
    norm_num [show (3:Fin 6) ≠ 0 by decide]
    constructor
    · rintro ⟨h,_⟩; linarith
    · rintro rfl; norm_num
  · change ((screen (strand 4 s)).2 = -2 ∧ -11 < (screen (strand 4 s)).1) ↔
      ((4:Fin 6)=0 ∧ s=1/2) ∨ ((4:Fin 6)=3 ∧ s=1/2)
    rw [view4]
    simp only [show (4:Fin 6) ≠ 0 by decide,show (4:Fin 6) ≠ 3 by decide,false_and,or_self,iff_false,not_false_eq_true]
    rintro ⟨h,k⟩; linarith
  · change ((screen (strand 5 s)).2 = -2 ∧ -11 < (screen (strand 5 s)).1) ↔
      ((5:Fin 6)=0 ∧ s=1/2) ∨ ((5:Fin 6)=3 ∧ s=1/2)
    rw [view5]
    simp only [show (5:Fin 6) ≠ 0 by decide,show (5:Fin 6) ≠ 3 by decide,false_and,or_self,iff_false,not_false_eq_true]
    rintro ⟨h,k⟩; linarith

end Trefoil.Diagram
