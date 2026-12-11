import TrexagonCompat
import StandardTorusHeights
import StandardTorusProfiles

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set
open private triangle_level pentagon_level from StandardTorusProfiles
noncomputable section
set_option maxHeartbeats 1500000

noncomputable def LiftedProfile (p : ScreenPlane) (z : ℝ) : Prop :=
    (triangleGauge p = 1 ∧ p.1 ≤ p.2 ∧ z = triangleUpperHeight p) ∨
    (triangleGauge p = 1 ∧ p.2 ≤ p.1 ∧ z = triangleLowerHeight p) ∨
    (pentagonGauge p = 1 ∧ p.1 ≤ p.2 ∧ z = pentagonUpperHeight p) ∨
    (pentagonGauge p = 1 ∧ p.2 ≤ p.1 ∧ z = pentagonLowerHeight p)

private noncomputable def HasLift (p : ScreenPlane) (z : ℝ) :=
    ∃ w ∈ range (polygonMap standardVertices), (centered w,w 2) = (p,z)

private noncomputable def triUpper (x y : ℝ) := (x= -1 ∧ -1≤y ∧ y≤15) ∨ (x+y=14 ∧ -1≤x ∧ x≤7)
private noncomputable def triLower (x y : ℝ) := (x+y=14 ∧ 7≤x ∧ x≤15) ∨ (y= -1 ∧ -1≤x ∧ x≤15)
private noncomputable def pentUpper (x y : ℝ) := (y= -1 ∧ -17≤x ∧ x≤ -1) ∨ (5*y-x=12 ∧ -17≤x ∧ x≤3)
private noncomputable def pentLower (x y : ℝ) := (x= -1 ∧ -17≤y ∧ y≤ -1) ∨ (5*x-2*y=29 ∧ -1≤x ∧ x≤7) ∨ (y=3 ∧ 3≤x ∧ x≤7)

local syntax "faces" : tactic
macro_rules
  | `(tactic|faces) => `(tactic| first | assumption | linarith | (constructor <;> faces) | (left; faces) | (right; faces))

private theorem triUpper_iff (x y : ℝ) :
    triUpper x y ↔ triangleGauge (x,y) = 1 ∧ x ≤ y := by
  rw [triangle_level]
  dsimp only [triUpper]
  constructor
  · rintro (⟨e,lo,hi⟩|⟨e,lo,hi⟩) <;> faces
  · rintro ⟨⟨_,_,_,h|h|h⟩,side⟩ <;> faces

private theorem triLower_iff (x y : ℝ) :
    triLower x y ↔ triangleGauge (x,y) = 1 ∧ y ≤ x := by
  rw [triangle_level]
  dsimp only [triLower]
  constructor
  · rintro (⟨e,lo,hi⟩|⟨e,lo,hi⟩) <;> faces
  · rintro ⟨⟨_,_,_,h|h|h⟩,side⟩ <;> faces

private theorem pentUpper_iff (x y : ℝ) :
    pentUpper x y ↔ pentagonGauge (x,y) = 1 ∧ x ≤ y := by
  rw [pentagon_level]
  dsimp only [pentUpper]
  constructor
  · rintro (⟨e,lo,hi⟩|⟨e,lo,hi⟩) <;> by_cases k : -x ≤ 1 <;> faces
  · rintro ⟨⟨_,_,_,l|l,h|h|h|⟨h,j⟩|⟨h,j⟩⟩,side⟩ <;> faces

private theorem pentLower_iff (x y : ℝ) :
    pentLower x y ↔ pentagonGauge (x,y) = 1 ∧ y ≤ x := by
  rw [pentagon_level]
  dsimp only [pentLower]
  constructor
  · rintro (⟨e,lo,hi⟩|⟨e,lo,hi⟩|⟨e,lo,hi⟩) <;> by_cases k : -x ≤ 1 <;> faces
  · rintro ⟨⟨_,_,_,l|l,h|h|h|⟨h,j⟩|⟨h,j⟩⟩,side⟩ <;> faces

private theorem lift_of_edge {x y z s : ℝ} {i : Fin 6}
    (hs : s∈Icc (0:ℝ) 1) (screen : (closedCentered i s).1 = (x,y))
    (height : (closedCentered i s).2 = z) : HasLift (x,y) z := by
  obtain ⟨w,hw,eq⟩ := closedCentered_trace i hs
  exact ⟨w,hw,eq.trans (Prod.ext screen height)⟩

theorem standard_lifted_profile_iff (p : ScreenPlane) (z : ℝ) :
    (∃ w ∈ range (polygonMap standardVertices), (centered w,w 2) = (p,z)) ↔ LiftedProfile p z := by
  obtain ⟨x,y⟩ := p
  change HasLift (x,y) z ↔ _
  unfold LiftedProfile
  simp only [Prod.fst,Prod.snd]
  have loci {P Q H : Prop} : P ∧ Q ∧ H ↔ (P ∧ Q) ∧ H := and_assoc.symm
  simp only [loci, ← triUpper_iff, ← triLower_iff, ← pentUpper_iff, ← pentLower_iff]
  constructor
  · rintro ⟨_,⟨⟨i,s⟩,rfl⟩,eq⟩
    change closedCentered i s.val = ((x,y),z) at eq
    have bounds : s.val∈Icc (0:ℝ) 1 := ⟨s.property.1,s.property.2.le⟩
    have lo := bounds.1
    have hi := bounds.2
    have h := closed_arc_heights s.val bounds
    have hz := congrArg Prod.snd eq
    have hx := congrArg (fun a : ScreenPlane × ℝ => a.1.1) eq
    have hy := congrArg (fun a : ScreenPlane × ℝ => a.1.2) eq
    have eqp := congrArg Prod.fst eq
    rw [closedCentered_coordinates] at hx hy
    fin_cases i
    · change -17+20*s.val = x at hx
      change -1+4*s.val = y at hy
      apply Or.inr ∘ Or.inr ∘ Or.inl
      constructor
      · unfold pentUpper
        right
        constructor <;> first | linarith | (constructor <;> linarith)
      · calc z = (closedCentered 0 s.val).2 := hz.symm
             _ = _ := (h.1).trans (congrArg pentagonUpperHeight eqp)
    · change 3+4*s.val = x at hx
      change 3 = y at hy
      apply Or.inr ∘ Or.inr ∘ Or.inr
      constructor
      · unfold pentLower
        right; right
        constructor <;> first | linarith | (constructor <;> linarith)
      · calc z = (closedCentered 1 s.val).2 := hz.symm
             _ = _ := (h.2.1).trans (congrArg pentagonLowerHeight eqp)
    · change 7-8*s.val = x at hx
      change 3-20*s.val = y at hy
      apply Or.inr ∘ Or.inr ∘ Or.inr
      constructor
      · unfold pentLower
        right; left
        constructor <;> first | linarith | (constructor <;> linarith)
      · calc z = (closedCentered 2 s.val).2 := hz.symm
             _ = _ := (h.2.2.1).trans (congrArg pentagonLowerHeight eqp)
    · change -1 = x at hx
      change -17+32*s.val = y at hy
      by_cases cut : s.val ≤ 1/2
      · apply Or.inr ∘ Or.inr ∘ Or.inr
        constructor
        · unfold pentLower
          left
          constructor <;> first | linarith | (constructor <;> linarith)
        · calc z = (closedCentered 3 s.val).2 := hz.symm
               _ = _ := (h.2.2.2.1 (by linarith)).trans (congrArg pentagonLowerHeight eqp)
      · apply Or.inl
        constructor
        · unfold triUpper
          left
          constructor <;> first | linarith | (constructor <;> linarith)
        · calc z = (closedCentered 3 s.val).2 := hz.symm
               _ = _ := (h.2.2.2.2.1 (by linarith)).trans (congrArg triangleUpperHeight eqp)
    · change -1+16*s.val = x at hx
      change 15-16*s.val = y at hy
      by_cases cut : s.val ≤ 1/2
      · apply Or.inl
        constructor
        · unfold triUpper
          right
          constructor <;> first | linarith | (constructor <;> linarith)
        · calc z = (closedCentered 4 s.val).2 := hz.symm
               _ = _ := (h.2.2.2.2.2.1 (by linarith)).trans (congrArg triangleUpperHeight eqp)
      · apply Or.inr ∘ Or.inl
        constructor
        · unfold triLower
          left
          constructor <;> first | linarith | (constructor <;> linarith)
        · calc z = (closedCentered 4 s.val).2 := hz.symm
               _ = _ := (h.2.2.2.2.2.2.1 (by linarith)).trans (congrArg triangleLowerHeight eqp)
    · change 15-32*s.val = x at hx
      change -1 = y at hy
      by_cases cut : s.val ≤ 1/2
      · apply Or.inr ∘ Or.inl
        constructor
        · unfold triLower
          right
          constructor <;> first | linarith | (constructor <;> linarith)
        · calc z = (closedCentered 5 s.val).2 := hz.symm
               _ = _ := (h.2.2.2.2.2.2.2.1 (by linarith)).trans (congrArg triangleLowerHeight eqp)
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        constructor
        · unfold pentUpper
          left
          constructor <;> first | linarith | (constructor <;> linarith)
        · calc z = (closedCentered 5 s.val).2 := hz.symm
               _ = _ := (h.2.2.2.2.2.2.2.2 (by linarith)).trans (congrArg pentagonUpperHeight eqp)
  · rintro (⟨loc,h⟩|⟨loc,h⟩|⟨loc,h⟩|⟨loc,h⟩)
    · rcases loc with ⟨face,lo,hi⟩|⟨face,lo,hi⟩
      · let s : ℝ := (y+17)/32
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 3 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (-1,-17+32*s) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.2.2.1 (by dsimp [s]; linarith)).trans ((congrArg triangleUpperHeight eqp).trans h.symm)
      · let s : ℝ := (x+1)/16
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 4 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (-1+16*s,15-16*s) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.2.2.2.1 (by dsimp [s]; linarith)).trans ((congrArg triangleUpperHeight eqp).trans h.symm)
    · rcases loc with ⟨face,lo,hi⟩|⟨face,lo,hi⟩
      · let s : ℝ := (x+1)/16
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 4 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (-1+16*s,15-16*s) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.2.2.2.2.1 (by dsimp [s]; linarith)).trans ((congrArg triangleLowerHeight eqp).trans h.symm)
      · let s : ℝ := (15-x)/32
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 5 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (15-32*s,-1) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.2.2.2.2.2.1 (by dsimp [s]; linarith)).trans ((congrArg triangleLowerHeight eqp).trans h.symm)
    · rcases loc with ⟨face,lo,hi⟩|⟨face,lo,hi⟩
      · let s : ℝ := (15-x)/32
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 5 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (15-32*s,-1) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.2.2.2.2.2.2 (by dsimp [s]; linarith)).trans ((congrArg pentagonUpperHeight eqp).trans h.symm)
      · let s : ℝ := (x+17)/20
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 0 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (-17+20*s,-1+4*s) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).1).trans ((congrArg pentagonUpperHeight eqp).trans h.symm)
    · rcases loc with ⟨face,lo,hi⟩|⟨face,lo,hi⟩|⟨face,lo,hi⟩
      · let s : ℝ := (y+17)/32
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 3 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (-1,-17+32*s) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.2.1 (by dsimp [s]; linarith)).trans ((congrArg pentagonLowerHeight eqp).trans h.symm)
      · let s : ℝ := (7-x)/8
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 2 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (7-8*s,3-20*s) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.2.1).trans ((congrArg pentagonLowerHeight eqp).trans h.symm)
      · let s : ℝ := (x-3)/4
        have hs : s∈Icc (0:ℝ) 1 := by dsimp [s]; constructor <;> linarith
        have eqp : (closedCentered 1 s).1 = (x,y) := by
          rw [closedCentered_coordinates]
          change (3+4*s,3) = (x,y)
          apply Prod.ext <;> dsimp [s] <;> linarith
        apply lift_of_edge hs eqp
        exact ((closed_arc_heights s hs).2.1).trans ((congrArg pentagonLowerHeight eqp).trans h.symm)
end
end Trefoil.OneHole.Extraction.SideDiagram
