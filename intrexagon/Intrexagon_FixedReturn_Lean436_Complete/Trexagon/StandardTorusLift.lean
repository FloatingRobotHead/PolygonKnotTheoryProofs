import TrexagonCompat
import StandardTorusPhase
import StandardTorusMatching
import StandardTorusHeights
import StandardTorusProfiles

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set Real Trefoil.Diagram StandardMatch
noncomputable section

noncomputable def profileRay (x : torusTrefoil true) := unalignCentered (doubleAngle x)
noncomputable def triangleMark (v : Plane) := (triangleGauge (unalignCentered v))⁻¹ • unalignCentered v
noncomputable def pentagonMark (v : Plane) := (pentagonGauge (unalignCentered v))⁻¹ • unalignCentered v

noncomputable def triangleAt (x : torusTrefoil true) := triangleMark (doubleAngle x)
noncomputable def pentagonAt (x : torusTrefoil true) := pentagonMark (doubleAngle x)

theorem continuous_profile_marks : Continuous triangleAt ∧ Continuous pentagonAt := by
  have cd : Continuous profileRay := unalign_continuous.comp continuous_angles.1
  have nz (x) : profileRay x ≠ 0 := by
    apply unalign_nonzero
    obtain ⟨t,rfl⟩ := mirrorPoint_onto x
    rw [(angles_at t).1]; intro e
    have h : cos (2*t)=0 := congrArg Prod.fst e
    have k : sin (2*t)=0 := congrArg Prod.snd e
    simpa [h,k] using! cos_sq_add_sin_sq (2*t)
  exact ⟨((gauges_continuous.1.comp cd).inv₀ (fun x => (gauges_pos (nz x)).1.ne')).smul cd,
         ((gauges_continuous.2.comp cd).inv₀ (fun x => (gauges_pos (nz x)).2.ne')).smul cd⟩

theorem seamMarks :
    triangleMark (1,0) = (7,7) ∧ pentagonMark (1,0) = (3,3) ∧
    triangleMark (-1,0) = (-1,-1) ∧ pentagonMark (-1,0)=(-1,-1) := by
  norm_num [triangleMark,pentagonMark,unalignCentered,triangleGauge,pentagonGauge,Prod.smul_mk]

noncomputable def polygonHeight (x : torusTrefoil true) :=
  if 0 ≤ (phase x).1 then
    if 0 ≤ (phase x).2 then triangleUpperHeight (triangleAt x) else triangleLowerHeight (triangleAt x)
  else
    if 0 ≤ (phase x).2 then pentagonLowerHeight (pentagonAt x) else pentagonUpperHeight (pentagonAt x)

theorem continuous_polygonHeight : Continuous polygonHeight := by
  obtain ⟨cT,cP⟩ := continuous_profile_marks
  obtain ⟨tU,tL,pU,pL⟩ := profile_heights_continuous
  obtain ⟨tu,tl,pu,pl,tu',pl',tl',pu'⟩ := profile_seam_heights
  obtain ⟨t,p,t',p'⟩ := seamMarks
  let T (x : torusTrefoil true) := if 0 ≤ (phase x).2 then triangleUpperHeight (triangleAt x) else triangleLowerHeight (triangleAt x)
  let P (x : torusTrefoil true) := if 0 ≤ (phase x).2 then pentagonLowerHeight (pentagonAt x) else pentagonUpperHeight (pentagonAt x)
  have ct : Continuous T := by
    apply continuous_if_le continuous_const continuous_angles.2.snd (tU.comp cT).continuousOn (tL.comp cT).continuousOn
    intro x eq
    change triangleUpperHeight (triangleMark (doubleAngle x)) = triangleLowerHeight (triangleMark (doubleAngle x))
    rw [positive_seam eq.symm,t,tu,tl]
  have cp : Continuous P := by
    apply continuous_if_le continuous_const continuous_angles.2.snd (pL.comp cP).continuousOn (pU.comp cP).continuousOn
    intro x eq
    change pentagonLowerHeight (pentagonMark (doubleAngle x)) = pentagonUpperHeight (pentagonMark (doubleAngle x))
    rw [positive_seam eq.symm,p,pl,pu]
  apply continuous_if_le continuous_const continuous_angles.2.fst ct.continuousOn cp.continuousOn
  intro x e
  dsimp only [T,P,triangleAt,pentagonAt]
  rw [negative_seam e.symm,t',p',tu',pl',tl',pu']

noncomputable def matchedHeight : C(torusTrefoil true,ℝ) := ⟨polygonHeight,continuous_polygonHeight⟩

theorem matchedHeight_at (t : ℝ) :
    matchedHeight (mirrorPoint t) =
    if 0 ≤ cos t then
      if 0 ≤ sin t then triangleUpperHeight (triangleMark (cos (2*t),sin (2*t)))
      else triangleLowerHeight (triangleMark (cos (2*t),sin (2*t)))
    else if 0 ≤ sin t then pentagonLowerHeight (pentagonMark (cos (2*t),sin (2*t)))
      else pentagonUpperHeight (pentagonMark (cos (2*t),sin (2*t))) := by
  simp [matchedHeight,polygonHeight,(angles_at t).1,(angles_at t).2,triangleAt,pentagonAt]

theorem matchedHeight_quadrants (t : ℝ) :
    let x := mirrorPoint t
    let d : Plane := (cos (2*t),sin (2*t))
    (0≤cos t → 0≤sin t → matchedHeight x=triangleUpperHeight (triangleMark d)) ∧
    (0≤cos t → sin t≤0 → matchedHeight x=triangleLowerHeight (triangleMark d)) ∧
    (cos t≤0 → sin t≤0 → matchedHeight x=pentagonUpperHeight (pentagonMark d)) ∧
    (cos t≤0 → 0≤sin t → matchedHeight x=pentagonLowerHeight (pentagonMark d)) := by
  dsimp only
  rw [matchedHeight_at]
  let d : Plane := (cos (2*t),sin (2*t))
  let TU := triangleUpperHeight (triangleMark d)
  let TL := triangleLowerHeight (triangleMark d)
  let PU := pentagonUpperHeight (pentagonMark d)
  let PL := pentagonLowerHeight (pentagonMark d)
  change ((0≤cos t → 0≤sin t → _=TU) ∧ (0≤cos t → sin t≤0 → _=TL) ∧
    (cos t≤0 → sin t≤0 → _=PU) ∧ (cos t≤0 → 0≤sin t → _=PL))
  obtain ⟨tu,tl,pu,pl,tu',pl',tl',pu'⟩ := profile_seam_heights
  obtain ⟨a,b,a',b'⟩ := seamMarks
  have onSin (hs : sin t=0) : TU=TL ∧ PL=PU := by
    have es : (phase (mirrorPoint t)).2=0 := by rw [(angles_at t).2]; exact hs
    have pos : d=(1,0) := (angles_at t).1.symm.trans (positive_seam es)
    dsimp only [TU,TL,PU,PL]
    rw [pos,a,b,tu,tl,pu,pl]; simp
  have onCos (hc : cos t=0) : TU=PL ∧ TL=PU := by
    have ec : (phase (mirrorPoint t)).1=0 := by rw [(angles_at t).2]; exact hc
    have neg : d=(-1,0) := (angles_at t).1.symm.trans (negative_seam ec)
    dsimp only [TU,TL,PU,PL]
    rw [neg,a',b',tu',tl',pu',pl']; simp
  by_cases hc : 0≤cos t <;> by_cases hs : 0≤sin t
  all_goals simp only [hc,hs,if_true,if_false]
  all_goals first
    | exact ⟨by intros; rfl,fun _ h => (onSin (le_antisymm h hs)).1,
        fun h k => ((onSin (le_antisymm k hs)).1).trans (onCos (le_antisymm h hc)).2,
        fun h _ => (onCos (le_antisymm h hc)).1⟩
    | exact ⟨fun _ h => h.elim,by intros; rfl,fun h _ => (onCos (le_antisymm h hc)).2,fun _ h => h.elim⟩
    | exact ⟨fun h _ => h.elim,fun h _ => h.elim,fun _ h => (onSin (le_antisymm h hs)).2,by intros; rfl⟩
    | exact ⟨fun h _ => h.elim,fun h _ => h.elim,by intros; rfl,fun _ h => h.elim⟩

end
end Trefoil.OneHole.Extraction.SideDiagram
