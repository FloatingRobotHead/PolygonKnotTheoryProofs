import IntrexagonContactWindows436
import IntrexagonSelectedRestoration436

/-!
# The original-arc and contact-order proof

The source windows and all clearance budgets are fixed before choosing the
auxiliary cuts. At an essential edited crossing, unavailable earlier cuts and
all later cuts are restored by actual relative graph motions. The available
earlier contacts precede every contact of the late original arc. The original
arc cone theorem then supplies a separating sphere, which is pulled back to
the unchanged essential crossing to obtain a contradiction.
-/

namespace Trefoil.Intrexagon
open Set Filter Metric Tangle OneHole OneHole.Extraction
open scoped Topology
noncomputable section

/-- Every knotted analytic closed curve has six cyclically ordered original
points whose polygon is a trefoil, by the original-arc contact-order argument. -/
theorem hasTrefoilHexagon_of_knotted (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) : HasTrefoilHexagon K := by
  classical
  by_contra noHexagon
  have nonplanar := nonplanar_of_knotted K knotted
  obtain ⟨bad,_badCount,centers,a,_anchor,exposed,fans,t,turn,_physicalHit,
    focus,_physicalFocus,prepared⟩ := prepared_loss_at_all_scales K knotted
  obtain ⟨W⟩ := contact_windows_exist K turn
  let lo (j : ℝ) := j-W.radius
  let hi (j : ℝ) := j+W.radius
  have around (j : ℝ) (_hj : j∈physicalSites K a t) : lo j<j ∧ j<hi j := by
    dsimp [lo,hi]
    exact ⟨sub_lt_self _ W.positiveRadius,lt_add_of_pos_right _ W.positiveRadius⟩
  obtain ⟨εcone,positiveCone,finish⟩ := uniform_scale_for_restored_trace_hexagon K exposed turn.2
  obtain ⟨εcut,positiveCut,insideWindows⟩ := localized_cuts_in_windows K turn.2 lo hi around
  let ε := min εcone (min εcut W.terminalRadius)
  have positive : 0<ε := lt_min positiveCone (lt_min positiveCut W.positiveTerminalRadius)
  have smallCone : ε ≤ εcone := min_le_left ..
  have smallCut : ε ≤ εcut := (min_le_right ..).trans (min_le_left ..)
  have smallTerminal : ε ≤ W.terminalRadius := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨E,localized,exactCuts,_endpointPlanes,ordered,avoiding,graphs⟩ := prepared ε positive
  obtain rfl : a=E.a := localized.anchor.symm
  have nearby : |E.b-t|<ε := by
    rw [abs_lt]
    have lb := E.times.2.1.trans E.times.2.2.1
    have br := E.times.2.2.2.1.trans E.times.2.2.2.2.1
    constructor <;> linarith [localized.bracket.1,localized.bracket.2.2.2]
  have terminal := W.nearReturn E.b (nearby.trans_le smallTerminal)
  let fan := (fans E.b terminal.1).some
  obtain ⟨C,affine,_free,room⟩ := marked_crossing_chart_central_affine_in_room E fan
  obtain ⟨cv,cw,_,_,_,_⟩ := C.central_fraction_bounds
  have event : E.b∈secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
    ⟨⟨(E.times.2.1.trans E.times.2.2.1).le,
      (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩,C.v,cv,C.w,cw,C.crossing⟩
  obtain ⟨G,allCuts⟩ := exactCuts C.i C.site
  have privateCut := allCuts E.b event
  have cut : OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G :=
    ⟨privateCut.order,privateCut.hits,privateCut.crosses⟩
  have interiorWindows := insideWindows focus E.toCrossingWindow (localized.mono smallCut)
  have physicalActive := (localized.sites C.i).mp C.site
  have activeAvailable := cut.available
    (interiorWindows C.i C.site (left_mem_Icc.mpr cut.order.2.1.le))
    (interiorWindows C.i C.site (right_mem_Icc.mpr cut.order.2.1.le))
  have planes (j : ℝ) (hj : j∈E.D.sites) : ∃ H : GoodCut K,
      H.normal (K.curve E.a)=H.level ∧ H.normal (K.curve (E.D.cut j).1)=H.level ∧
      H.normal (K.curve (E.D.cut j).2)=H.level := by
    obtain ⟨H,ha,hl,hr⟩ := avoiding j hj
    exact ⟨H.toGoodCut,ha,hl,hr⟩
  obtain ⟨restored⟩ := restore_selected_unavailable C nonplanar ordered graphs planes
    W.depth W.screen W.chart.2 lo hi interiorWindows terminal.2.1
    (fun j hj => W.positive j ((localized.sites j).mp hj))
  let J := availableEarlier C W.depth W.screen lo hi
  have earlier : J ⊆ E.D.earlierSites C.i := fun _ hj => (Finset.mem_filter.mp hj).1
  have currentCenter : (obstructedSecants K E.b).Countable :=
    centers E.b (avoiding.crossing_center_not_mem E.times.2.2.2.2.2 C.site event)
  let station (j : ℝ) := W.depth (K.curve j-K.curve E.a)
  have positions (j : ℝ) (hj : j∈physicalSites K E.a t) :
      station j∈Ioo (0:ℝ) 1 ∧ K.curve j=edge (K.curve E.a) (K.curve t) (station j) :=
    physical_station_in_chart W.depth W.normalized hj
  have sourceWindows (j : ℝ) (hj : j∈physicalSites K E.a t) :
      E.a<lo j ∧ lo j<j ∧ j<hi j ∧ hi j<E.b :=
    ⟨(W.bounds j hj).1,(around j hj).1,(around j hj).2,(terminal.2.2 j hj).1⟩
  have stationOrder (j : ℝ) (hj : j∈J) : BeforeLateContacts K E.a t j C.i := by
    obtain ⟨early,inside⟩ := Finset.mem_filter.mp hj
    obtain ⟨site,before⟩ := Finset.mem_filter.mp early
    have physical := (localized.sites j).mp site
    have window := sourceWindows j physical
    have available := _root_.Intrexagon.ContactOrder.available_of_hull_at_regular_return
      K W.depth W.screen W.chart.1 (window.2.1.trans window.2.2.1) localized.regular.2
      (W.positive j physical) (terminal.2.2 j physical).2 inside ⟨window.1,window.2.2.2⟩
    obtain ⟨first,later⟩ := _root_.Intrexagon.ContactOrder.available_contacts_order
      K nonplanar noHexagon W.depth W.screen W.chart terminal.1.2
      (physicalSites K E.a t) (fun j => (lo j,hi j)) station positions sourceWindows
      (fun p hp q hq pq => (W.sourceOrder p hp q hq pq).le)
      W.positive (fun j hj => (terminal.2.2 j hj).2) W.depthOrder currentCenter
      physical physicalActive before available activeAvailable
    exact before_late_contacts_of_station_order K turn.2 station positions physical physicalActive first later
  exact noHexagon (finish focus E (localized.mono smallCone) C J earlier stationOrder fan
    affine room G cut restored)

/-- The public theorem statement, proved by the original-arc contact-order route. -/
theorem mainClaim : MainClaim := hasTrefoilHexagon_of_knotted

end
end Trefoil.Intrexagon
