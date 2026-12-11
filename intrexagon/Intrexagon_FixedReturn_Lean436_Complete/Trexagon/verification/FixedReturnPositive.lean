import Intrexagon.FixedReturn

open Trefoil Set

/-- A control that imports and uses an actual newly compiled component. -/
example (g : ℝ → Space) {c x : ℝ} (h : c ≤ x) :
    FixedReturn.advancingChord g c c x = g x :=
  FixedReturn.advancingChord_zero_cut g h

#print axioms Trefoil.FixedReturn.original_arc_cone_collision_supplies_hexagon

/-- The completed proof inhabits the original public main statement. -/
example : MainClaim := FixedReturn.mainClaim

/-- Its only mathematical inputs are the original analytic knot and its
nontrivial knot type. -/
example (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve)) :
    HasTrefoilHexagon K := FixedReturn.hasTrefoilHexagon_of_knotted K knotted

#print axioms Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted
#print axioms Trefoil.FixedReturn.mainClaim
