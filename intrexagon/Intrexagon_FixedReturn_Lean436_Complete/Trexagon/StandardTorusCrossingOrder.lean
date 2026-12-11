import TrexagonCompat
import StandardTorusLift
import StandardTorusDiagramLift

namespace Trefoil.Diagram.StandardMatch
open Set Real
open Trefoil.OneHole
open private ref_param from InscribedTrefoilWithHole
noncomputable section

theorem order_of_three (h : torusTrefoil true → ℝ)
    (c₁ : h (mirrorPoint (π/6)) < h (mirrorPoint (π/6+π)))
    (c₂ : h (mirrorPoint (π/2+π)) < h (mirrorPoint (π/2)))
    (c₃ : h (mirrorPoint (5*π/6)) < h (mirrorPoint (5*π/6+π))) :
    ∀ x y : torusTrefoil true, planar x.val=planar y.val → x.val 2<y.val 2 → h x < h y := by
  have phase {s t : ℝ} (hs : s∈Ico 0 (2*π)) (ht : t∈Ico 0 (2*π)) (lt : s<t)
      (eq : torusScreen s=torusScreen t) :
      (torusHeight t<torusHeight s → h (mirrorPoint s)<h (mirrorPoint t)) ∧
      (torusHeight s<torusHeight t → h (mirrorPoint t)<h (mirrorPoint s)) := by
    obtain ⟨rfl,p⟩ := (torus_double_points hs.1 ht.2 lt).mp eq
    obtain ⟨a,b,c,op⟩ := torus_crossing_heights
    rcases p with rfl|rfl|rfl <;> rw [op]
    · rw [a]; exact ⟨fun _ => c₁,fun k => False.elim (by linarith)⟩
    · rw [b]; exact ⟨fun k => False.elim (by linarith),fun _ => c₂⟩
    · rw [c]; exact ⟨fun _ => c₃,fun k => False.elim (by linarith)⟩
  intro x y e z
  obtain ⟨s,hs,xs⟩ := ref_param x
  obtain ⟨t,ht,yt⟩ := ref_param y
  have px : mirrorPoint s = x := Subtype.ext xs
  have py : mirrorPoint t = y := Subtype.ext yt
  subst x; subst y
  change torusScreen s=torusScreen t at e
  change -torusHeight s < -torusHeight t at z
  rcases lt_trichotomy s t with lt|eq|gt
  · exact (phase hs ht lt e).1 (neg_lt_neg_iff.mp z)
  · subst t; exact (lt_irrefl _ z).elim
  · exact (phase ht hs gt e.symm).2 (neg_lt_neg_iff.mp z)

open Trefoil.OneHole.Extraction.SideDiagram

private theorem profile_crossing_marks :
    let v₁ : Plane := (1/2,√3/2)
    let v₂ : Plane := (1/2,-(√3/2))
    triangleMark v₁ = (-1,11/5) ∧ pentagonMark v₁ = (-1,11/5) ∧
    triangleMark v₂ = (27/5,-1) ∧ pentagonMark v₂ = (27/5,-1) := by
  dsimp only
  have h : √(3:ℝ) ≠ 0 := by positivity
  have p : unalignCentered (1/2,√3/2) = (-1/544,11/2720) := by
    apply Prod.ext <;> dsimp [unalignCentered] <;> field_simp [h] <;> ring
  have n : unalignCentered (1/2,-(√3/2)) = (27/5440,-1/1088) := by
    apply Prod.ext <;> dsimp [unalignCentered] <;> field_simp [h] <;> ring
  norm_num [triangleMark,pentagonMark,p,n,triangleGauge,pentagonGauge,Prod.smul_mk]

theorem matched_height_order :
    ∀ x y : torusTrefoil true, planar x.val=planar y.val → x.val 2<y.val 2 →
      matchedHeight x < matchedHeight y := by
  obtain ⟨a,b,c,d⟩ := profile_crossing_marks
  obtain ⟨_,_,e,f⟩ := seamMarks
  have ca : cos (5*π/6) = -(√3/2) := by
    rw [show 5*π/6=π-π/6 by ring,cos_pi_sub,cos_pi_div_six]
  have sa : sin (5*π/6) = 1/2 := by
    rw [show 5*π/6=π-π/6 by ring,sin_pi_sub,sin_pi_div_six]
  have cb : cos (2*(5*π/6)) = 1/2 := by
    rw [show 2*(5*π/6)=2*π-π/3 by ring,cos_sub]
    simp [cos_pi_div_three]
  have sb : sin (2*(5*π/6)) = -(√3/2) := by
    rw [show 2*(5*π/6)=2*π-π/3 by ring,sin_sub]
    simp [sin_pi_div_three]
  have rt : 0 < √(3:ℝ)/2 := by positivity
  have double (t : ℝ) : 2*(t+π)=2*t+2*π := by ring
  apply order_of_three
  all_goals
    simp only [matchedHeight_at,double,cos_add_two_pi,sin_add_two_pi,cos_add_pi,sin_add_pi,
      show 2*(π/6)=π/3 by ring,show 2*(π/2)=π by ring,ca,sa,cb,sb,cos_pi_div_three,sin_pi_div_three,
      cos_pi_div_six,sin_pi_div_six,cos_pi_div_two,sin_pi_div_two,cos_pi,sin_pi,a,b,c,d,e,f]
    norm_num [not_le.mpr rt,rt.le,rt,triangleUpperHeight,triangleLowerHeight,pentagonUpperHeight,pentagonLowerHeight]

end
end Trefoil.Diagram.StandardMatch
