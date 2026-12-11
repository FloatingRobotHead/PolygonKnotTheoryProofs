import TrexagonCompat
import StandardBraidView

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set
noncomputable section

noncomputable def triangleUpperHeight (p : ScreenPlane) := -(p.1+1)/64
noncomputable def triangleLowerHeight (p : ScreenPlane) := (p.2-p.1-16)/128
noncomputable def pentagonUpperHeight (p : ScreenPlane) := (37*p.2-p.1+20)/128
noncomputable def pentagonLowerHeight (p : ScreenPlane) := (-(p.1+1)+3*max 0 (2*p.2-p.1+1))/8

theorem profile_heights_continuous : Continuous triangleUpperHeight ∧ Continuous triangleLowerHeight ∧
    Continuous pentagonUpperHeight ∧ Continuous pentagonLowerHeight := by
  unfold triangleUpperHeight triangleLowerHeight pentagonUpperHeight pentagonLowerHeight
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem profile_seam_heights :
    triangleUpperHeight (7,7) = -(1/8) ∧ triangleLowerHeight (7,7) = -(1/8) ∧
    pentagonUpperHeight (3,3) = 1 ∧ pentagonLowerHeight (3,3) = 1 ∧
    triangleUpperHeight (-1,-1) = 0 ∧ pentagonLowerHeight (-1,-1) = 0 ∧
    triangleLowerHeight (-1,-1) = -(1/8) ∧ pentagonUpperHeight (-1,-1) = -(1/8) := by
  norm_num [triangleUpperHeight,triangleLowerHeight,pentagonUpperHeight,pentagonLowerHeight]

noncomputable def closedCentered (i : Fin 6) (s : ℝ) : ScreenPlane × ℝ :=
  let x := edge (standardVertices i) (standardVertices (i+1)) s
  (centered x,x 2)

theorem closedCentered_trace (i : Fin 6) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ∃ w ∈ range (polygonMap standardVertices), (centered w,w 2) = closedCentered i s := by
  by_cases lt : s<1
  · exact ⟨_,⟨(i,⟨s,hs.1,lt⟩),rfl⟩,rfl⟩
  · have eq : s=1 := le_antisymm hs.2 (le_of_not_gt lt)
    refine ⟨_,⟨(i+1,⟨0,by norm_num,by norm_num⟩),rfl⟩,?_⟩
    simp [closedCentered,polygonMap,edge,eq]

theorem closedCentered_coordinates (i : Fin 6) (s : ℝ) :
    closedCentered i s =
      (![ ((-17+20*s,-1+4*s),s), ((3+4*s,3),1-2*s), ((7-8*s,3-20*s),s-1),
          ((-1,-17+32*s),0), ((-1+16*s,15-16*s),-s/4), ((15-32*s,-1),(s-1)/4)]
        : Fin 6 → ScreenPlane × ℝ) i := by
  fin_cases i <;> apply Prod.ext <;> try apply Prod.ext
  · change 16*((1-s)*(-1)+s*(1/4))-1=-17+20*s
    ring
  · change 16*((1-s)*(0)+s*(1/4))-1=-1+4*s
    ring
  · change (1-s)*(0)+s*(1)=s
    ring
  · change 16*((1-s)*(1/4)+s*(1/2))-1=3+4*s
    ring
  · change 16*((1-s)*(1/4)+s*(1/4))-1=3
    ring
  · change (1-s)*(1)+s*(-1)=1-2*s
    ring
  · change 16*((1-s)*(1/2)+s*(0))-1=7-8*s
    ring
  · change 16*((1-s)*(1/4)+s*(-1))-1=3-20*s
    ring
  · change (1-s)*(-1)+s*(0)=s-1
    ring
  · change 16*((1-s)*(0)+s*(0))-1=-1
    ring
  · change 16*((1-s)*(-1)+s*(1))-1=-17+32*s
    ring
  · change (1-s)*(0)+s*(0)=0
    ring
  · change 16*((1-s)*(0)+s*(1))-1=-1+16*s
    ring
  · change 16*((1-s)*(1)+s*(0))-1=15-16*s
    ring
  · change (1-s)*(0)+s*(-(1/4))=-s/4
    ring
  · change 16*((1-s)*(1)+s*(-1))-1=15-32*s
    ring
  · change 16*((1-s)*(0)+s*(0))-1=-1
    ring
  · change (1-s)*(-(1/4))+s*(0)=(s-1)/4
    ring

theorem closed_arc_heights (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    (closedCentered 0 s).2=pentagonUpperHeight (closedCentered 0 s).1 ∧
    (closedCentered 1 s).2=pentagonLowerHeight (closedCentered 1 s).1 ∧
    (closedCentered 2 s).2=pentagonLowerHeight (closedCentered 2 s).1 ∧
    (s≤1/2 → (closedCentered 3 s).2=pentagonLowerHeight (closedCentered 3 s).1) ∧
    (1/2≤s → (closedCentered 3 s).2=triangleUpperHeight (closedCentered 3 s).1) ∧
    (s≤1/2 → (closedCentered 4 s).2=triangleUpperHeight (closedCentered 4 s).1) ∧
    (1/2≤s → (closedCentered 4 s).2=triangleLowerHeight (closedCentered 4 s).1) ∧
    (s≤1/2 → (closedCentered 5 s).2=triangleLowerHeight (closedCentered 5 s).1) ∧
    (1/2≤s → (closedCentered 5 s).2=pentagonUpperHeight (closedCentered 5 s).1) := by
  simp only [closedCentered_coordinates]
  obtain ⟨lo,hi⟩ := hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change s=(37*(-1+4*s)-(-17+20*s)+20)/128
    ring
  · change 1-2*s=(-((3+4*s)+1)+3*max 0 (2*(3)-(3+4*s)+1))/8
    rw [max_eq_right (by linarith)]
    ring
  · change s-1=(-((7-8*s)+1)+3*max 0 (2*(3-20*s)-(7-8*s)+1))/8
    rw [max_eq_left (by linarith)]
    ring
  · intro cut
    change 0=(-((-1)+1)+3*max 0 (2*(-17+32*s)-(-1)+1))/8
    rw [max_eq_left (by linarith)]
    ring
  · intro cut
    change 0=-((-1)+1)/64
    ring
  · intro cut
    change -s/4=-((-1+16*s)+1)/64
    ring
  · intro cut
    change -s/4=((15-16*s)-(-1+16*s)-16)/128
    ring
  · intro cut
    change (s-1)/4=((-1)-(15-32*s)-16)/128
    ring
  · intro cut
    change (s-1)/4=(37*(-1)-(15-32*s)+20)/128
    ring
end
end Trefoil.OneHole.Extraction.SideDiagram
