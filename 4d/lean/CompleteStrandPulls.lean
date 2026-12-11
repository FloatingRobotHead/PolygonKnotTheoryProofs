import PulledChildDisplay
import NamedPullCorners
import RephaseDrawing
import ActualDeletionFormula
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight Progress EdgeStrip EdgeStrip.Selected
noncomputable section

/-- Every first strand pull in the GPV reduction admits the prescribed signed
child drawing, and every named ordinary resolution preserves oriented knot type. -/
theorem proved_resolution_pulls : ResolutionPulls := by
  rintro ⟨W,sg⟩ D a c e ha hc hb hi first
  obtain ⟨A,interior,rephase⟩ := interior_drawing D
  let E := of_move A.shows W.property ha hc hb hi
  have pi : (A.labels.symm E.i).val=a := by simp [E,of_move]
  have cj : (A.labels.symm E.j).val=c := by simp [E,of_move]
  have he : E.e=e := rfl
  have fwd := PullRule.pivot_forward W.property ha hb first
  obtain ⟨B,room⟩ := box_with_room E (shift:=0) (by simpa using interior)
    (fun q => by simpa using (A.shadow.inPeriod q).2)
  obtain ⟨K⟩ := make_scale E.before B.positive
  let ρ := min B.width (1/4:ℝ)/2
  have rp : 0<ρ := half_pos (lt_min B.positive (by norm_num))
  have rwid : ρ<B.width := (half_lt_self (lt_min B.positive (by norm_num : (0:ℝ)<1/4))).trans_le (min_le_left ..)
  have rsmall : ρ<1/4 := (half_lt_self (lt_min B.positive (by norm_num : (0:ℝ)<1/4))).trans_le (min_le_right ..)
  let T := roleShadow B K rp rwid.le rsmall.le
  let M := childShadowIndex W.val sg ha c e A.labels E
  have display : Display (child W.val sg a c e) (childSigns W.val sg c e) T M :=
    child_display B K A.labels ha (fun h => W.property.separate h hc) pi cj rp rwid.le rsmall.le room A.shows fwd
  let C : Drawing (child W.val sg a c e) (childSigns W.val sg c e) := ⟨_,T,M,display⟩
  let Y := fullPull classicalRule (W,sg) ha hc hb hi
  have oc : (child W.val sg a c e).Ordered := Y.1.property
  have sorted (j : Fin (A.count+2)) : T.visit (j,false)<T.visit (j,true) := by
    obtain ⟨z,rfl⟩ := M.surjective j
    exact (display.order z z false true).mp (oc.2.2 _ (Finset.mem_union.mp z.property))
  refine ⟨C,fun p => same_trans (rephase p) (same_of_ambient ?_)⟩
  exact named_corner_transport ha e B K rp rwid rsmall A.shows W.property pi cj he fwd sorted p

/-- The common bounded formula now requires only the terminal comparison. -/
theorem manuscript_of_terminal_comparison {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (desc : TerminalResolutionMatches) : Manuscript4d d v :=
  manuscript_of_resolution_geometry d v proved_resolution_pulls desc

#print axioms proved_resolution_pulls
#print axioms manuscript_of_terminal_comparison
end
end KnotRemanence.Oriented.PullValue
