import IntrexagonNewApproachManuscript436
import Lean.Util.FoldConsts

/-! Executable inspection of checked declarations; not a proof premise. -/
open Lean Elab Command

private def declarationClosure (env : Environment) (root : Name) :
    Except String (NameSet × NameMap Name) := Id.run do
  let mut queue : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut parent : NameMap Name := {}
  seen := seen.insert root
  parent := parent.insert root root
  let mut index := 0
  for _ in [0:200000] do
    if index >= queue.size then
      return .ok (seen,parent)
    let name := queue[index]!
    index := index+1
    match env.checked.get.find? name with
    | some info =>
      for child in info.getUsedConstantsAsSet.toArray do
        if !seen.contains child then
          seen := seen.insert child
          parent := parent.insert child name
          queue := queue.push child
    | none => return .error s!"Missing checked declaration during traversal: {name}"
  return .error "Declaration traversal exceeded its explicit node budget."

private def tracePath (parent : NameMap Name) (root target : Name) : Except String (List Name) := Id.run do
  let mut current := target
  let mut result := [target]
  for _ in [0:200000] do
    if current == root then return .ok result
    match parent.find? current with
    | none => return .error s!"Missing parent of {current}"
    | some next =>
      current := next
      result := next :: result
  return .error "Parent traversal exceeded its explicit node budget."

run_cmd do
  let env := (← getEnv).setExporting false
  let root := ``Trefoil.Intrexagon.hasTrefoilHexagon_of_knotted
  let (seen,parent) ← match declarationClosure env root with
    | .error error => throwError "{error}"
    | .ok result => pure result
  logInfo m!"CHECKED_DEPENDENCY_CONSTANTS: {seen.toArray.size}"
  for target in [
      ``Trefoil.Intrexagon.prepared_loss_at_all_scales,
      ``Trefoil.Intrexagon.generic_countable_obstructed_secants,
      ``Trefoil.Intrexagon.almost_every_avoiding_plane_anchor,
      ``Trefoil.Intrexagon.contact_windows_exist,
      ``Intrexagon.ContactOrder.available_contacts_order,
      ``Intrexagon.ContactOrder.hexagon_after_changing_return,
      ``Intrexagon.ReversedChords.hexagon_of_two_reversed_chords,
      ``Trefoil.Intrexagon.common_late_cone_clearance,
      ``Trefoil.OneHole.Extraction.restore_selected_unavailable,
      ``Trefoil.OneHole.Extraction.assemble_restored_chord_traces,
      ``Trefoil.OneHole.Extraction.hexagon_of_restored_source_traces,
      ``Trefoil.OneHole.Extraction.original_arcs_clear_at_all_small_scales] do
    unless seen.contains target do
      throwError "The final proof does not depend on the advertised new step {target}."
    match tracePath parent root target with
    | .error error => throwError "{error}"
    | .ok path => logInfo m!"COMPILED_DEPENDENCY_PATH: {String.intercalate " -> " (path.map toString)}"
  for target in [
      `Trefoil.OneHole.Extraction.DirectAligned.direct_main_claim,
      `Trefoil.OneHole.Extraction.DirectAligned.direct_circle_claim,
      `Trefoil.OneHole.Extraction.DirectAligned.direct_manuscript_claim,
      `Trefoil.OneHole.Extraction.prepared_main_claim,
      `Trefoil.OneHole.Extraction.prepared_circle_claim,
      `Trefoil.OneHole.Extraction.prepared_manuscript_claim,
      `Trefoil.OneHole.Extraction.PreparedTransition.hexagon,
      `Trefoil.OneHole.Extraction.hexagon_of_selected_ruling,
      `Trefoil.OneHole.Extraction.DirectAligned.aligned_loss_excluded] do
    if seen.contains target then
      throwError "The new proof unexpectedly invokes an old endpoint or ruling conclusion: {target}."
    logInfo m!"NO_OLD_ENDPOINT_DEPENDENCY: {target}"
  let mut projectModules : NameSet := {}
  for name in seen.toArray do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx]!
      let s := mod.toString
      unless ["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "ImportGraph"].any
          (fun p => s==p || s.startsWith (p++".")) do
        projectModules := projectModules.insert mod
  logInfo m!"PROJECT_PROOF_DEPENDENCY_MODULE_COUNT: {projectModules.toArray.size}"
  logInfo m!"PROJECT_PROOF_DEPENDENCY_MODULES: {projectModules.toArray.qsort Name.lt}"

#check Trefoil.Intrexagon.hasTrefoilHexagon_of_knotted
#check Trefoil.Intrexagon.mainClaim
#check Trefoil.Intrexagon.circleClaim
#check Trefoil.Intrexagon.manuscriptClaim
#print Trefoil.AnalyticKnot
#print Trefoil.HasTrefoilHexagon
#print Trefoil.AmbientIsotopic
#print axioms Trefoil.Intrexagon.hasTrefoilHexagon_of_knotted
#print axioms Trefoil.Intrexagon.mainClaim
#print axioms Trefoil.Intrexagon.circleClaim
#print axioms Trefoil.Intrexagon.manuscriptClaim
