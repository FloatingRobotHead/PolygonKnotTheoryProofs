import TrexagonCompat
import StandardTorusLiftedProfile
import StandardTorusLift
import StandardTorusSourceAngles
import StandardTorusAlignment
import StandardTorusDiagramLift

namespace Trefoil.Diagram.StandardMatch
open Real Set OneHole OneHole.Extraction.SideDiagram
noncomputable section

theorem matched_trace (F : Plane → Plane)
    (tri : ∀ t, 0≤cos t → F (alignCentered (sheetPoint triangleGauge t))=torusScreen t)
    (pent : ∀ t, cos t≤0 → F (alignCentered (sheetPoint pentagonGauge t))=torusScreen t) :
    (fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) ''
      range (polygonMap standardVertices) =
      range (fun x : torusTrefoil true => liftPoint (planar x.val) (matchedHeight x)) := by
  ext z; constructor
  · rintro ⟨w,hw,rfl⟩
    let p := centered w
    have profile := (standard_lifted_profile_iff p (w 2)).mp ⟨w,hw,rfl⟩
    have go {t : ℝ} (scr : F (alignCentered p)=torusScreen t)
        (ht : matchedHeight (mirrorPoint t)=w 2) :
        liftPoint (F (alignCentered (centered w))) (w 2) ∈
          range (fun x : torusTrefoil true => liftPoint (planar x.val) (matchedHeight x)) := by
      refine ⟨mirrorPoint t,?_⟩
      change liftPoint (torusScreen t) (matchedHeight (mirrorPoint t))=liftPoint (F (alignCentered p)) _
      rw [ht,scr]
    rcases profile with ⟨g,s,h⟩|⟨g,s,h⟩|⟨g,s,h⟩|⟨g,s,h⟩
    · obtain ⟨t,c,k,eq⟩ := (triangle_angles p g).1 s
      apply go (eq ▸ tri t c)
      exact ((matchedHeight_quadrants t).1 c k).trans ((congrArg triangleUpperHeight eq).trans h.symm)
    · obtain ⟨t,c,k,eq⟩ := (triangle_angles p g).2 s
      apply go (eq ▸ tri t c)
      exact ((matchedHeight_quadrants t).2.1 c k).trans ((congrArg triangleLowerHeight eq).trans h.symm)
    · obtain ⟨t,c,k,eq⟩ := (pentagon_angles p g).1 s
      apply go (eq ▸ pent t c)
      exact ((matchedHeight_quadrants t).2.2.1 c k).trans ((congrArg pentagonUpperHeight eq).trans h.symm)
    · obtain ⟨t,c,k,eq⟩ := (pentagon_angles p g).2 s
      apply go (eq ▸ pent t c)
      exact ((matchedHeight_quadrants t).2.2.2 c k).trans ((congrArg pentagonLowerHeight eq).trans h.symm)
  · rintro ⟨u,rfl⟩
    obtain ⟨t,rfl⟩ := mirrorPoint_onto u
    let h := matchedHeight (mirrorPoint t)
    have go {p : Plane} (scr : F (alignCentered p)=torusScreen t) (prof : LiftedProfile p h) :
        liftPoint (planar (mirrorPoint t).val) h ∈
          (fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) ''
            range (polygonMap standardVertices) := by
      obtain ⟨w,hw,e⟩ := (standard_lifted_profile_iff p h).mpr prof
      have eq₁ : centered w=p := congrArg Prod.fst e
      have eq₂ : w 2=h := congrArg Prod.snd e
      exact ⟨w,hw, by change liftPoint _ _=liftPoint (torusScreen t) _; rw [eq₁,eq₂,scr]⟩
    obtain ⟨gt,gp⟩ := sheet_gauge t
    obtain ⟨st,lt,sp,lp⟩ := sheet_sides t
    obtain ⟨tu,tl,pu,pl⟩ := matchedHeight_quadrants t
    rcases le_total 0 (cos t) with c|c <;> rcases le_total 0 (sin t) with k|k
    · exact go (tri t c) (Or.inl ⟨gt,st.mp (by rw [sin_two_mul]; positivity),tu c k⟩)
    · exact go (tri t c) (Or.inr (Or.inl ⟨gt,lt.mp (by rw [sin_two_mul]; nlinarith [mul_nonpos_of_nonpos_of_nonneg k c]),tl c k⟩))
    · exact go (pent t c) (Or.inr (Or.inr (Or.inr ⟨gp,lp.mp (by rw [sin_two_mul]; nlinarith [mul_nonpos_of_nonneg_of_nonpos k c]),pl c k⟩)))
    · exact go (pent t c) (Or.inr (Or.inr (Or.inl ⟨gp,sp.mp (by rw [sin_two_mul]; nlinarith [mul_nonneg_of_nonpos_of_nonpos k c]),pu c k⟩)))

theorem standard_isotopic_of_marks (F : Plane → Plane)
    (motion : ∀ S : Set Space, AmbientIsotopic S ((fun x => liftPoint (F (planar x)) (x 2)) '' S))
    (tri : ∀ t, 0≤cos t → F (alignCentered (sheetPoint triangleGauge t))=torusScreen t)
    (pent : ∀ t, cos t≤0 → F (alignCentered (sheetPoint pentagonGauge t))=torusScreen t)
    (order : ∀ x y : torusTrefoil true, planar x.val=planar y.val →
      x.val 2<y.val 2 → matchedHeight x<matchedHeight y) :
    AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil true) := by
  have first := align_motion (range (polygonMap standardVertices))
  have second := first.trans (motion _)
  rw [image_image] at second
  change AmbientIsotopic (range (polygonMap standardVertices))
    ((fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) '' range (polygonMap standardVertices)) at second
  rw [matched_trace F tri pent] at second
  exact second.trans (isotopic_of_torus_height true matchedHeight order)
end
end Trefoil.Diagram.StandardMatch
