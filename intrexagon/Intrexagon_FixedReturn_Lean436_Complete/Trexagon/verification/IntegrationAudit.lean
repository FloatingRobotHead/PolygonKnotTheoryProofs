import TrexagonPreparedTransition
import TrexagonDirectManuscript
import Lean.Util.FoldConsts

/-! Executable inspection of the compiled proof terms, not a mathematical premise. -/

open Lean Elab Command

private def dependencyPath (env : Environment) (root target : Name) :
    Except String (Option (List Name)) := Id.run do
  let mut queue : Array (List Name) := #[[root]]
  let mut seen : NameSet := {}
  seen := seen.insert root
  let mut index := 0
  for _ in [0:200000] do
    if index >= queue.size then
      return .ok none
    let path := queue[index]!
    index := index + 1
    let name := path.head!
    if name == target then
      return .ok (some path.reverse)
    match env.checked.get.find? name with
    | some info =>
      for child in info.getUsedConstantsAsSet.toArray do
        if !seen.contains child then
          seen := seen.insert child
          queue := queue.push (child :: path)
    | none =>
      return .error s!"Missing declaration during dependency traversal: {name}"
  return .error "Dependency traversal exceeded its explicit node budget."

run_cmd do
  let env := (← getEnv).setExporting false
  let root := ``Trefoil.OneHole.Extraction.prepared_main_claim
  for target in [
      ``Trefoil.OneHole.Extraction.protected_radial_clear_at_all_small_scales,
      ``Trefoil.OneHole.Extraction.private_radial_clear_at_all_small_scales] do
    match dependencyPath env root target with
    | .error error => throwError "{error}"
    | .ok none => throwError "The compiled endpoint does not depend on {target}."
    | .ok (some path) =>
      logInfo m!"COMPILED_DEPENDENCY_PATH: {String.intercalate " -> " (path.map toString)}"
  for target in [
      ``Trefoil.OneHole.Extraction.DirectAligned.direct_main_claim,
      ``Trefoil.OneHole.Extraction.DirectAligned.direct_circle_claim,
      ``Trefoil.OneHole.Extraction.DirectAligned.direct_manuscript_claim] do
    match dependencyPath env root target with
    | .error error => throwError "{error}"
    | .ok none => logInfo m!"NO_OLD_ENDPOINT_DEPENDENCY: {target}"
    | .ok (some _) => throwError "Unexpected use of the old final endpoint {target}."

#print axioms Trefoil.OneHole.Extraction.prepared_main_claim
#print axioms Trefoil.OneHole.Extraction.prepared_manuscript_claim
