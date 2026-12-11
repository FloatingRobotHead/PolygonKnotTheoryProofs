import IntrexagonNewApproach436
import Lean.Util.FoldConsts
set_option maxHeartbeats 0
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let start := `Trefoil.Intrexagon.mainClaim
  let mut todo : Array Name := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then
      continue
    seen := seen.insert n
    if let some info := env.find? n then
      for d in info.getUsedConstantsAsSet.toList do
        if !seen.contains d then todo := todo.push d
  logInfo m!"Recursive declaration dependency count: {seen.toList.length}"
  let forbidden : Array Name := #[
    `Trefoil.OneHole.Extraction.DirectAligned.direct_main_claim,
    `Trefoil.OneHole.Extraction.prepared_main_claim,
    `Trefoil.OneHole.main_from_diagram_realization,
    `Trefoil.OneHole.Extraction.main_from_smoothing_transfer]
  for n in forbidden do
    if seen.contains n then throwError "Old global endpoint is a dependency: {n}"
    logInfo m!"Old global endpoint absent: {n}"
  let required : Array Name := #[
    `Intrexagon.ContactOrder.available_contacts_order,
    `Intrexagon.ReversedChords.hexagon_of_two_reversed_chords,
    `Trefoil.Intrexagon.generic_countable_obstructed_secants,
    `Trefoil.Intrexagon.CutPlanesAvoid.crossing_center_not_mem,
    `Trefoil.OneHole.Extraction.restore_selected_unavailable,
    `Trefoil.OneHole.Extraction.before_late_contacts_of_station_order]
  for n in required do
    unless seen.contains n do throwError "Required new route component absent: {n}"
    logInfo m!"New route component present: {n}"
#print axioms Trefoil.Intrexagon.mainClaim
