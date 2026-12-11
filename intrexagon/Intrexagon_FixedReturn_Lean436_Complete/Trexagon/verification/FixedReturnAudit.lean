import Intrexagon.FixedReturn
import Lean.Util.FoldConsts

/-!
Executable inspection of the checked declarations in the new fixed-return
modules and the two ported recognition modules.  This file is verification
code, not a mathematical premise or an overall fixed-return theorem.

All declarations owned by the selected imported modules are inspected,
including private and generated declarations.  The dependency traversal reads
the actual checked constant types and values, rather than the import graph or
precomputed axiom metadata.  Its explicit node budget makes an incomplete
traversal an error.
-/

open Lean Elab Command

private def selectedModule (name : Name) : Bool :=
  name.toString.startsWith "Intrexagon.FixedReturn." ||
    name == `ThreePiercingChamber || name == `ThreePiercingTransverse

private def owningModule? (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index]?

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def declarationClosure (env : Environment) (roots : Array Name) :
    Except String (NameSet × NameMap Name) := Id.run do
  let mut queue : Array Name := #[]
  let mut seen : NameSet := {}
  let mut parent : NameMap Name := {}
  for root in roots do
    if !seen.contains root then
      seen := seen.insert root
      parent := parent.insert root root
      queue := queue.push root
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
  return .error "Declaration traversal exceeded its explicit 200000-node budget."

private def dependencyPath (parent : NameMap Name) (target : Name) :
    Except String (List Name) := Id.run do
  let mut current := target
  let mut result := [target]
  for _ in [0:200000] do
    match parent.find? current with
    | none => return .error s!"Missing dependency parent of {current}"
    | some next =>
      if next == current then return .ok result
      current := next
      result := next :: result
  return .error "Dependency path exceeded its explicit 200000-node budget."

private def pathText (parent : NameMap Name) (target : Name) : String :=
  match dependencyPath parent target with
  | .ok path => String.intercalate " -> " (path.map toString)
  | .error error => error

private def forbiddenNames : Array Name := #[
  `Trefoil.Intrexagon.hasTrefoilHexagon_of_knotted,
  `Trefoil.Intrexagon.mainClaim,
  `Trefoil.Intrexagon.circleClaim,
  `Trefoil.Intrexagon.manuscriptClaim,
  `Trefoil.OneHole.Extraction.DirectAligned.direct_main_claim,
  `Trefoil.OneHole.Extraction.DirectAligned.direct_circle_claim,
  `Trefoil.OneHole.Extraction.DirectAligned.direct_manuscript_claim,
  `Trefoil.OneHole.Extraction.prepared_main_claim,
  `Trefoil.OneHole.Extraction.prepared_circle_claim,
  `Trefoil.OneHole.Extraction.prepared_manuscript_claim,
  `Trefoil.OneHole.Extraction.PreparedTransition.hexagon,
  `Trefoil.OneHole.Extraction.hexagon_of_selected_ruling,
  `Trefoil.OneHole.Extraction.DirectAligned.aligned_loss_excluded,
  `Trefoil.OneHole.Extraction.original_arcs_clear_at_all_small_scales,
  `Trefoil.OneHole.Extraction.original_arc_cone_collision_supplies_hexagon,
  `Trefoil.OneHole.Extraction.curved_geometry_at_all_small_scales,
  `Trefoil.OneHole.Extraction.trexagon_of_small_curved_hit,
  `Trefoil.OneHole.Extraction.private_radial_clear_at_all_small_scales,
  `Trefoil.OneHole.Extraction.protected_radial_clear_at_all_small_scales,
  `Trefoil.OneHole.Extraction.SideDiagram.side_target_of_piercing,
  `Trefoil.OneHole.Extraction.SideDiagram.side_model_of_piercing,
  `Trefoil.OneHole.Extraction.SideDiagram.side_mirror_of_piercing,
  `Trefoil.OneHole.Extraction.corner_incidence_supplies_hexagon,
  `Trefoil.OneHole.Extraction.closed_corner_collision_supplies_hexagon,
  `Trefoil.OneHole.Extraction.OriginalArcCut.early_cone_misses_late_triangle,
  `Trefoil.OneHole.Extraction.OriginalArcCut.late_cone_misses_early_triangle,
  `Trefoil.OneHole.Extraction.OriginalArcCut.late_triangle_misses_early_corner
]

private def forbiddenDependency (name : Name) : Bool :=
  let user := privateToUserName name
  forbiddenNames.contains user ||
    user.toString.startsWith "Trefoil.OneHole.Extraction.DirectAligned.direct_" ||
    user.toString.startsWith "Trefoil.OneHole.Extraction.prepared_"

private def externalModule (name : Name) : Bool :=
  ["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "ProofWidgets",
    "Plausible", "ImportGraph", "LeanSearchClient", "Cli"].any
      (fun modulePrefix => name.toString == modulePrefix ||
        name.toString.startsWith (modulePrefix++"."))

private def requiredModules : Array Name := #[
  `Intrexagon.FixedReturn.Recognition,
  `Intrexagon.FixedReturn.AnchoredGeometry,
  `Intrexagon.FixedReturn.AnchoredConeGeometry,
  `Intrexagon.FixedReturn.AnchoredRecognition,
  `Intrexagon.FixedReturn.ChordCollisions,
  `Intrexagon.FixedReturn.RadialMotion,
  `Intrexagon.FixedReturn.Restoration,
  `Intrexagon.FixedReturn.AdvancingChord,
  `Intrexagon.FixedReturn.Support,
  `Intrexagon.FixedReturn.ConeClearance,
  `Intrexagon.FixedReturn.ProjectedCrossing,
  `Intrexagon.FixedReturn.HeightGraph,
  `Intrexagon.FixedReturn.RetainedFamily,
  `Intrexagon.FixedReturn.OrderedChords,
  `Intrexagon.FixedReturn.OrderedSweep,
  `Intrexagon.FixedReturn.OrderedMotion,
  `Intrexagon.FixedReturn.GraphFamilyMotion,
  `Intrexagon.FixedReturn.ProtectedContraction,
  `Intrexagon.FixedReturn.PrescribedSeparator,
  `Intrexagon.FixedReturn.AnchoredCorner,
  `Intrexagon.FixedReturn.CornerClearance,
  `Intrexagon.FixedReturn.StageAttachments,
  `Intrexagon.FixedReturn.PhysicalResolution,
  `Intrexagon.FixedReturn.OriginalResolution,
  `Intrexagon.FixedReturn.ResolutionBall,
  `Intrexagon.FixedReturn.ConeComparison,
  `Intrexagon.FixedReturn.ClearedSeparator,
  `Intrexagon.FixedReturn.ShellResolution,
  `Intrexagon.FixedReturn.ShellTraceExchange,
  `Intrexagon.FixedReturn.StageResolution,
  `Intrexagon.FixedReturn.SelectedResolutions,
  `Intrexagon.FixedReturn.ResolutionProfile,
  `Intrexagon.FixedReturn.ClearingTransport,
  `Intrexagon.FixedReturn.LocalComparison,
  `Intrexagon.FixedReturn.StageComparison,
  `Intrexagon.FixedReturn.PreparationCones,
  `Intrexagon.FixedReturn.PreparationReturn,
  `Intrexagon.FixedReturn.PreparationPlanes,
  `Intrexagon.FixedReturn.PreparationGeometry,
  `Intrexagon.FixedReturn.PreparationStatus,
  `Intrexagon.FixedReturn.PreparationOrdered,
  `Intrexagon.FixedReturn.PreparationScale,
  `Intrexagon.FixedReturn.EndpointPerturbation,
  `Intrexagon.FixedReturn.FinitePrivateMotion,
  `Intrexagon.FixedReturn.OrderedSubfamily,
  `Intrexagon.FixedReturn.SupportedPruning,
  `Intrexagon.FixedReturn.PreparedFamily,
  `Intrexagon.FixedReturn.PreparedEndpointPerturbation,
  `Intrexagon.FixedReturn.PrunedComparison,
  `Intrexagon.FixedReturn.Conclusion,
  `ThreePiercingChamber,
  `ThreePiercingTransverse
]

/-- Each pair also records whether the root is meant to avoid the old global
`GoodCut` type itself.  Compatibility adapters `ofGoodCut` are deliberately
outside this additional check; their stronger inputs remain explicit.
Global preparation roots also retain the stronger legacy local-preparation
ancestry. They remain subject to the complete axiom, unsafe/partial, and
forbidden-final-endpoint checks; this Boolean only controls the extra
no-global-GoodCut condition.
-/
private def endpointChecks : Array (Name × Bool × Array Name) := #[
  (`Trefoil.FixedReturn.three_piercings_trefoil, false,
    #[`Trefoil.Nondevelopable.chamber_trefoil,
      `Trefoil.ThreePiercingChamber.chamber_of_transverse_incidences]),
  (`Trefoil.FixedReturn.OriginalArcCut.geometry, true, #[]),
  (`Trefoil.FixedReturn.original_arc_collision_curvedSix, true, #[]),
  (`Trefoil.FixedReturn.trefoil_of_curvedSix, true,
    #[`Trefoil.Nondevelopable.chamber_trefoil]),
  (`Trefoil.FixedReturn.original_arc_cone_collision_supplies_hexagon, true,
    #[`Trefoil.FixedReturn.original_arc_collision_curvedSix,
      `Trefoil.FixedReturn.trefoil_of_curvedSix]),
  (`Trefoil.FixedReturn.original_arcs_clear_at_all_small_scales, true,
    #[`Trefoil.FixedReturn.original_arc_cone_collision_supplies_hexagon]),
  (`Trefoil.FixedReturn.early_arc_clears_late_cone_at_all_small_scales, true,
    #[`Trefoil.FixedReturn.original_arcs_clear_at_all_small_scales]),
  (`Trefoil.FixedReturn.restore_unavailable_cut_relative, true,
    #[`Trefoil.Cap.replace_graph_marked_off_track]),
  (`Trefoil.FixedReturn.restore_supported_active_cut_relative, true,
    #[`Trefoil.Cap.replace_graph_marked_off_track,
      `Trefoil.FixedReturn.AnchoredGoodCut.strict_at_supported_hit]),
  (`Trefoil.FixedReturn.halfspace_cut_graph_track_clear, true, #[]),
  (`Trefoil.FixedReturn.ChordReturnCollision.projected_crossings, true,
    #[`Trefoil.source_crossing_resolutions]),
  (`Trefoil.FixedReturn.finite_chord_return_collisions, true, #[]),
  (`Trefoil.FixedReturn.analytic_projected_crossing_of_fractions, true,
    #[`Trefoil.FixedReturn.ChordReturnCollision.transverse_moving_endpoint]),
  (`Trefoil.FixedReturn.ChordReturnCollision.analytic_projected_crossing, true,
    #[`Trefoil.FixedReturn.analytic_projected_crossing_of_fractions]),
  (`Trefoil.FixedReturn.retained_cutoff_clear_late_cone, true,
    #[`Trefoil.FixedReturn.early_arc_clears_late_cone_at_all_small_scales]),
  (`Trefoil.FixedReturn.retained_path_clears_cone_and_fixed_corner, true,
    #[`Trefoil.FixedReturn.early_arc_clears_late_cone_at_all_small_scales]),
  (`Trefoil.FixedReturn.retained_pieces_have_radial_separator, true,
    #[`Trefoil.FixedReturn.early_arc_clears_late_cone_at_all_small_scales,
      `Trefoil.sphere_of_clear_radial_contraction]),
  (`Trefoil.FixedReturn.radial_traces_ambient_isotopic_fixing, false,
    #[`Trefoil.FixedReturn.radial_graph_isotopy_moving_pole]),
  (`Trefoil.FixedReturn.advancingChord_joint_continuous, false,
    #[`Trefoil.FixedReturn.advancingChord]),
  (`Trefoil.FixedReturn.heightCoordinates, true, #[]),
  (`Trefoil.FixedReturn.HeightCoordinates.inverse_hasDerivAt, true, #[]),
  (`Trefoil.FixedReturn.HeightCoordinates.advance_joint_continuous, true,
    #[`Trefoil.FixedReturn.advancingChord_joint_continuous,
      `Trefoil.FixedReturn.HeightCoordinates.graph_hasDerivAt]),
  (`Trefoil.FixedReturn.HeightCoordinates.advance_image, true,
    #[`Trefoil.FixedReturn.advancingChord_image]),
  (`Trefoil.FixedReturn.OrderedWindows.continuous_stage_parameterization, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.retainedFamily_joint_continuous,
      `Trefoil.FixedReturn.OrderedWindows.stageTrace_decomposition]),
  (`Trefoil.FixedReturn.OrderedWindows.finite_labelled_events, true,
    #[`Trefoil.FixedReturn.finite_chord_return_collisions]),
  (`Trefoil.FixedReturn.OrderedWindows.exists_ordinary_change, true,
    #[`Trefoil.FixedReturn.first_ordinary_change,
      `Trefoil.FixedReturn.OrderedWindows.clipped_motion]),
  (`Trefoil.FixedReturn.height_graphs_nearby_ambient, true,
    #[`Trefoil.Cap.fiber_tracks_relative]),
  (`Trefoil.FixedReturn.height_graph_family_ambient, true,
    #[`Trefoil.FixedReturn.height_graphs_nearby_ambient]),
  (`Trefoil.FixedReturn.chord_return_disjoint_of_no_collision, true,
    #[`Trefoil.FixedReturn.original_interval_misses_regular_return]),
  (`Trefoil.FixedReturn.OrderedWindows.regular_stage_motion, true,
    #[`Trefoil.FixedReturn.height_graphs_nearby_ambient,
      `Trefoil.FixedReturn.chord_return_disjoint_of_no_collision]),
  (`Trefoil.FixedReturn.OrderedWindows.exists_ordinary_change_of_private_stages, true,
    #[`Trefoil.FixedReturn.heightCoordinates,
      `Trefoil.FixedReturn.height_graphs_nearby_ambient,
      `Trefoil.FixedReturn.OrderedWindows.exists_ordinary_change,
      `Trefoil.FixedReturn.AnchoredGoodCut.no_original_return_contact]),
  (`Trefoil.FixedReturn.compact_protected_cutoff, true,
    #[`Trefoil.FixedReturn.bounded_cutoff_affine_lipschitz]),
  (`Trefoil.FixedReturn.protected_contraction_motion, true,
    #[`Trefoil.small_displacement_motion]),
  (`Trefoil.FixedReturn.protected_early_path_contraction, true,
    #[`Trefoil.FixedReturn.protected_contraction_motion,
      `Trefoil.FixedReturn.early_arc_clears_late_cone_at_all_small_scales]),
  (`Trefoil.FixedReturn.shared_point_separator_from_crossing_geometry, true,
    #[`Trefoil.FixedReturn.shared_point_separator_of_cap,
      `Trefoil.FixedReturn.early_axial_height_of_cone_clearance,
      `Trefoil.FixedReturn.late_axial_height_of_cone_clearance]),
  (`Trefoil.FixedReturn.separator_shell_is_local, true, #[]),
  (`Trefoil.FixedReturn.side_target_of_piercing, true,
    #[`Trefoil.FixedReturn.side_model_of_piercing]),
  (`Trefoil.FixedReturn.corner_incidence_supplies_hexagon, true,
    #[`Trefoil.FixedReturn.side_target_of_piercing,
      `Trefoil.OneHole.Extraction.side_six_of_corner_incidence]),
  (`Trefoil.FixedReturn.closed_corner_collision_supplies_hexagon, true,
    #[`Trefoil.FixedReturn.corner_incidence_supplies_hexagon]),
  (`Trefoil.FixedReturn.retained_cone_misses_late_triangle, true,
    #[`Trefoil.FixedReturn.closed_corner_collision_supplies_hexagon]),
  (`Trefoil.FixedReturn.late_cone_misses_early_triangle, true,
    #[`Trefoil.FixedReturn.retained_cone_misses_late_triangle]),
  (`Trefoil.FixedReturn.PrivateStageGeometry.early_late_corner_clearance, true,
    #[`Trefoil.FixedReturn.PrivateStageGeometry.retained_early_active_attachment,
      `Trefoil.FixedReturn.PrivateStageGeometry.original_late_active_attachment,
      `Trefoil.FixedReturn.retained_cone_misses_late_triangle,
      `Trefoil.FixedReturn.late_cone_misses_early_triangle]),
  (`Trefoil.FixedReturn.ChordReturnCollision.normal_projected_crossing, true,
    #[`Trefoil.FixedReturn.exists_normal_direction,
      `Trefoil.FixedReturn.analytic_projected_crossing_direction]),
  (`Trefoil.FixedReturn.normalRepair_injOn, true,
    #[`Trefoil.FixedReturn.normalRepair_height]),
  (`Trefoil.FixedReturn.normalRepair_localized_nearby_ambient, true,
    #[`Trefoil.FixedReturn.normalRepair_ambient,
      `Trefoil.FixedReturn.normalRepair_nearby_clearance,
      `Trefoil.FixedReturn.exists_resolution_profile_local,
      `Trefoil.FixedReturn.height_graph_family_ambient]),
  (`Trefoil.FixedReturn.normal_separation_hasDerivAt, true,
    #[`Trefoil.FixedReturn.chordHeight_hasDerivAt]),
  (`Trefoil.FixedReturn.normal_separation_eventually_ne, true,
    #[`Trefoil.FixedReturn.normal_separation_hasDerivAt]),
  (`Trefoil.FixedReturn.ChordReturnCollision.height_projected_crossing, true,
    #[`Trefoil.FixedReturn.horizontal_transverse_direction,
      `Trefoil.FixedReturn.analytic_projected_crossing_direction]),
  (`Trefoil.FixedReturn.HeightCoordinates.source_resolution_localized_nearby_ambient, true,
    #[`Trefoil.FixedReturn.normalRepair_localized_nearby_ambient,
      `Trefoil.FixedReturn.HeightCoordinates.graph_hasDerivAt]),
  (`Trefoil.FixedReturn.HeightCoordinates.actual_crossing_ball_resolutions, true,
    #[`Trefoil.FixedReturn.ChordReturnCollision.height_projected_crossing,
      `Trefoil.FixedReturn.HeightCoordinates.source_resolution_localized_nearby_ambient,
      `Trefoil.FixedReturn.normal_bump_ball_window,
      `Trefoil.FixedReturn.normal_bump_trace_outside_ball,
      `Trefoil.FixedReturn.normal_separation_hasDerivAt]),
  (`Trefoil.FixedReturn.normal_bump_ball_window, true, #[]),
  (`Trefoil.FixedReturn.normal_bump_trace_outside_ball, true, #[]),
  (`Trefoil.FixedReturn.clear_actual_early_loop, true,
    #[`Trefoil.FixedReturn.protected_early_path_contraction,
      `Trefoil.FixedReturn.retained_originals_miss_late_triangle,
      `Trefoil.FixedReturn.late_cone_misses_early_triangle]),
  (`Trefoil.FixedReturn.cleared_loop_has_flat_separator, true,
    #[`Trefoil.FixedReturn.clear_actual_early_loop,
      `Trefoil.FixedReturn.shared_point_separator_at_vertex,
      `Trefoil.FixedReturn.shared_point_separator_from_crossing_geometry]),
  (`Trefoil.FixedReturn.crossing_ball_of_attachments, true, #[]),
  (`Trefoil.FixedReturn.flat_shell_bumps_ambient, true,
    #[`Trefoil.FixedReturn.radial_graph_isotopy_closed_shell,
      `Trefoil.FixedReturn.flat_cap_radial_profile,
      `Trefoil.FixedReturn.flatCapCurve_ne_return]),
  (`Trefoil.FixedReturn.flatCapCurve_chord_formula, true,
    #[`Trefoil.FixedReturn.capChordDirection]),
  (`Trefoil.FixedReturn.flat_shell_full_bumps_ambient, true,
    #[`Trefoil.FixedReturn.flat_shell_bumps_ambient,
      `Trefoil.FixedReturn.flatCapCurve_split,
      `Trefoil.FixedReturn.flat_shell_remainder_fixed]),
  (`Trefoil.FixedReturn.PrivateStageGeometry.actual_stage_crossing_ball_resolutions, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.actual_crossing_ball_resolutions,
      `Trefoil.FixedReturn.HeightCoordinates.advance_mem_ball,
      `Trefoil.FixedReturn.heightCoordinates]),
  (`Trefoil.FixedReturn.OrderedWindows.exists_selected_opposite_resolutions, true,
    #[`Trefoil.FixedReturn.OrderedWindows.exists_ordinary_change_of_private_stages,
      `Trefoil.FixedReturn.PrivateStageGeometry.actual_stage_crossing_ball_resolutions,
      `Trefoil.FixedReturn.simple_zero_crosses]),
  (`Trefoil.FixedReturn.HeightCoordinates.actual_crossing_uniform_resolutions, true,
    #[`Trefoil.FixedReturn.ChordReturnCollision.height_projected_crossing,
      `Trefoil.FixedReturn.HeightCoordinates.source_resolution_localized_nearby_ambient,
      `Trefoil.FixedReturn.normal_bump_ball_window,
      `Trefoil.FixedReturn.normal_separation_hasDerivAt]),
  (`Trefoil.FixedReturn.PrivateStageGeometry.actual_stage_uniform_resolutions, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.actual_crossing_uniform_resolutions,
      `Trefoil.FixedReturn.HeightCoordinates.advance_mem_ball]),
  (`Trefoil.FixedReturn.OrderedWindows.exists_selected_uniform_opposite_resolutions, true,
    #[`Trefoil.FixedReturn.OrderedWindows.exists_ordinary_change_of_private_stages,
      `Trefoil.FixedReturn.PrivateStageGeometry.actual_stage_uniform_resolutions,
      `Trefoil.FixedReturn.simple_zero_crosses]),
  (`Trefoil.FixedReturn.HeightCoordinates.bumpedSourceTrace_split, true,
    #[`Trefoil.FixedReturn.advancing_bump_image,
      `Trefoil.FixedReturn.HeightCoordinates.bumpedSourceTrace_height_image]),
  (`Trefoil.FixedReturn.heightBumpedChord_image, true,
    #[`Trefoil.FixedReturn.flatCapLine_eq_edge]),
  (`Trefoil.FixedReturn.HeightCoordinates.bumpedSourceTrace_shell, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.bumpedSourceTrace_split,
      `Trefoil.FixedReturn.heightBumpedChord_image]),
  (`Trefoil.FixedReturn.shellProfile_zero_outside, true, #[]),
  (`Trefoil.FixedReturn.exists_shellProfile_confined, true,
    #[`Trefoil.FixedReturn.shellProfile_dist_le]),
  (`Trefoil.FixedReturn.flatCapLine_image, true,
    #[`Trefoil.FixedReturn.heightBumpedChord_image]),
  (`Trefoil.FixedReturn.capChordDirection_ne_return_of_late_height, true,
    #[`Trefoil.FixedReturn.flatCapLine_eq_edge]),
  (`Trefoil.FixedReturn.cleared_crossing_shell_exists, true,
    #[`Trefoil.FixedReturn.cleared_loop_has_flat_separator,
      `Trefoil.FixedReturn.seg_subset_crossing_arms]),
  (`Trefoil.FixedReturn.ClearedCrossingShell.transport, true, #[]),
  (`Trefoil.FixedReturn.physical_resolutions_equivalent, true,
    #[`Trefoil.FixedReturn.cleared_crossing_shell_exists,
      `Trefoil.FixedReturn.exists_shellProfile_confined,
      `Trefoil.FixedReturn.shellProfile_zero_outside,
      `Trefoil.FixedReturn.heightBumpedChord_image,
      `Trefoil.FixedReturn.flat_shell_full_bumps_ambient,
      `Trefoil.FixedReturn.ClearedCrossingShell.transport]),
  (`Trefoil.FixedReturn.PrivateStageGeometry.resolutionTrace_early_late, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.bumpedSourceTrace_split,
      `Trefoil.FixedReturn.OrderedWindows.fixedTrace_union_suffix]),
  (`Trefoil.FixedReturn.OrderedWindows.hasTrefoilHexagon_of_private_opposite, true,
    #[`Trefoil.FixedReturn.OrderedWindows.exists_selected_uniform_opposite_resolutions,
      `Trefoil.FixedReturn.physical_resolutions_equivalent,
      `Trefoil.FixedReturn.PrivateStageGeometry.resolutionTrace_early_late,
      `Trefoil.FixedReturn.protected_early_path_contraction,
      `Trefoil.FixedReturn.flat_shell_full_bumps_ambient,
      `Trefoil.FixedReturn.radial_graph_isotopy_closed_shell]),
  (`Trefoil.FixedReturn.contact_windows_private_opposite, true,
    #[`Trefoil.FixedReturn.OrderedWindows.hasTrefoilHexagon_of_private_opposite,
      `Trefoil.FixedReturn.contact_windows_protect_previous_chords]),
  (`Trefoil.FixedReturn.available_of_unsupported_window, true,
    #[`Intrexagon.ContactOrder.available_of_hull_at_regular_return,
      `Trefoil.Intrexagon.Availability.supporting_plane_of_not_mem_projected_hull]),
  (`Trefoil.FixedReturn.station_order_before_late_contacts, true, #[]),
  (`Trefoil.FixedReturn.unsupported_windows_before_late_contacts, true,
    #[`Trefoil.FixedReturn.available_of_unsupported_window,
      `Intrexagon.ContactOrder.available_contacts_order,
      `Trefoil.FixedReturn.station_order_before_late_contacts]),
  (`Trefoil.FixedReturn.common_fixed_return_cone_budget, true,
    #[`Trefoil.Intrexagon.near_late_arc_and_corner_clear]),
  (`Trefoil.FixedReturn.uniform_source_window_cone_clearance, true,
    #[`Trefoil.FixedReturn.common_fixed_return_cone_budget]),
  (`Trefoil.FixedReturn.contact_windows_protect_previous_chords, true,
    #[`Trefoil.FixedReturn.unsupported_windows_before_late_contacts,
      `Trefoil.FixedReturn.uniform_source_window_cone_clearance,
      `Intrexagon.ReversedChords.hexagon_of_two_reversed_chords,
      `Trefoil.DirectSampling.hasHexagon_of_chamberSamples]),
  (`Trefoil.FixedReturn.dense_return_centers, true,
    #[`Trefoil.Intrexagon.generic_countable_obstructed_secants]),
  (`Trefoil.FixedReturn.ReturnCenter.line_clear, true, #[]),
  (`Trefoil.FixedReturn.ReturnCenter.no_contact, true,
    #[`Trefoil.FixedReturn.ReturnCenter.line_clear]),
  (`Trefoil.FixedReturn.ReturnCenter.dense_partners, true, #[]),
  (`Trefoil.FixedReturn.choose_return_center_in_interval, true,
    #[`Trefoil.FixedReturn.dense_return_centers]),
  (`Trefoil.FixedReturn.choose_return_center_near, true,
    #[`Trefoil.FixedReturn.dense_return_centers]),
  (`Trefoil.FixedReturn.exposed_transition_with_generic_returns, true,
    #[`Trefoil.knotted_has_physical_transition,
      `Trefoil.FixedReturn.dense_return_centers,
      `Trefoil.Intrexagon.contact_windows_exist]),
  (`Trefoil.FixedReturn.derivative_eq_of_original_point_eq, true, #[]),
  (`Trefoil.FixedReturn.ReturnCenter.no_parallel_at_line_hit, true,
    #[`Trefoil.FixedReturn.derivative_eq_of_original_point_eq,
      `Trefoil.FixedReturn.ReturnCenter.line_clear]),
  (`Trefoil.FixedReturn.ReturnCenter.countable_bad_cutting_points, true,
    #[`Trefoil.FixedReturn.ReturnCenter.no_parallel_at_line_hit]),
  (`Trefoil.FixedReturn.ReturnCenter.dense_anchored_good_cuts, true,
    #[`Trefoil.FixedReturn.ReturnCenter.countable_bad_cutting_points]),
  (`Trefoil.FixedReturn.ReturnCenter.choose_cutting_points, true,
    #[`Trefoil.FixedReturn.ReturnCenter.dense_anchored_good_cuts]),
  (`Trefoil.FixedReturn.countable_height_critical_sources, true, #[]),
  (`Trefoil.FixedReturn.ReturnCenter.choose_cutting_points_with_heights, true,
    #[`Trefoil.FixedReturn.ReturnCenter.countable_bad_cutting_points,
      `Trefoil.FixedReturn.countable_height_critical_sources]),
  (`Trefoil.FixedReturn.local_private_source_room, true, #[]),
  (`Trefoil.FixedReturn.PrivateSourceRoom.original_inside, true, #[]),
  (`Trefoil.FixedReturn.PrivateSourceRoom.chord_inside_room, true, #[]),
  (`Trefoil.FixedReturn.PrivateSourceRoom.original_safe, true, #[]),
  (`Trefoil.FixedReturn.private_stage_geometries_in_rooms, true,
    #[`Trefoil.FixedReturn.local_private_source_room,
      `Trefoil.FixedReturn.PrivateSourceRoom.original_inside,
      `Trefoil.FixedReturn.PrivateSourceRoom.chord_inside_room,
      `Trefoil.FixedReturn.PrivateSourceRoom.original_safe]),
  (`Trefoil.FixedReturn.stage_geometries_of_source_rooms, true,
    #[`Trefoil.FixedReturn.PrivateSourceRoom.original_safe,
      `Trefoil.FixedReturn.PrivateSourceRoom.chord_inside_room]),
  (`Trefoil.FixedReturn.private_stage_geometries_near_sites, true,
    #[`Trefoil.FixedReturn.private_stage_geometries_in_rooms]),
  (`Trefoil.FixedReturn.private_stage_geometries_near_finite_sites, true,
    #[`Trefoil.FixedReturn.local_private_source_room,
      `Trefoil.FixedReturn.stage_geometries_of_source_rooms]),
  (`Trefoil.FixedReturn.LocalizedLoss.opposite_interval, false, #[]),
  (`Trefoil.FixedReturn.LocalizedLoss.generic_fixed_return_opposite, false,
    #[`Trefoil.FixedReturn.LocalizedLoss.opposite_interval,
      `Trefoil.FixedReturn.choose_return_center_in_interval]),
  (`Trefoil.FixedReturn.prepared_fixed_return_opposite_at_all_scales, false,
    #[`Trefoil.Intrexagon.prepared_loss_at_all_scales,
      `Trefoil.FixedReturn.LocalizedLoss.generic_fixed_return_opposite]),
  (`Trefoil.ResolvedSweep.cut_intervals_pairwise_disjoint, true, #[]),
  (`Trefoil.ResolvedSweep.cuts_strictly_ordered, true,
    #[`Trefoil.ResolvedSweep.cut_intervals_pairwise_disjoint]),
  (`Trefoil.ResolvedSweep.orderedWindows, true,
    #[`Trefoil.ResolvedSweep.cuts_strictly_ordered]),
  (`Trefoil.ResolvedSweep.orderedWindows_prefix_zero, true,
    #[`Trefoil.FixedReturn.OrderedWindows.prefixTrace_zero]),
  (`Trefoil.ResolvedSweep.orderedWindows_prefix_all, true,
    #[`Trefoil.ResolvedSweep.orderedWindows_retainedParams_all,
      `Trefoil.ResolvedSweep.orderedWindows_previousChords_all]),
  (`Trefoil.ResolvedSweep.orderedWindows_finished_collision_free, true, #[]),
  (`Trefoil.ResolvedSweep.orderedWindows_finished_chords_clear, true,
    #[`Trefoil.ResolvedSweep.segment_intersection]),
  (`Trefoil.FixedReturn.source_close_of_curve_close, true, #[]),
  (`Trefoil.FixedReturn.finite_source_close_of_curve_close, true,
    #[`Trefoil.FixedReturn.source_close_of_curve_close]),
  (`Trefoil.FixedReturn.LocalizedLoss.cut_endpoints_close, true, #[]),
  (`Trefoil.FixedReturn.prepared_fixed_return_source_close, false,
    #[`Trefoil.FixedReturn.prepared_fixed_return_opposite_at_all_scales,
      `Trefoil.FixedReturn.finite_source_close_of_curve_close,
      `Trefoil.FixedReturn.LocalizedLoss.cut_endpoints_close]),
  (`Trefoil.FixedReturn.shortenedChord_joint_continuous, true,
    #[`Trefoil.FixedReturn.shortenedChord]),
  (`Trefoil.FixedReturn.shortenedChord_image, true,
    #[`Trefoil.FixedReturn.shortenedChord_on_chord]),
  (`Trefoil.FixedReturn.shortenedChord_nearby_ambient, true,
    #[`Trefoil.FixedReturn.height_graphs_nearby_ambient,
      `Trefoil.FixedReturn.shortenedChord_joint_continuous,
      `Trefoil.FixedReturn.shortenedChord_height,
      `Trefoil.FixedReturn.shortenedChord_image]),
  (`Trefoil.FixedReturn.HeightCoordinates.left_endpoint_nearby_ambient, true,
    #[`Trefoil.FixedReturn.shortenedChord_nearby_ambient,
      `Trefoil.FixedReturn.HeightCoordinates.graph_image]),
  (`Trefoil.FixedReturn.HeightCoordinates.left_endpoint_interval_ambient_union, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.left_endpoint_nearby_ambient,
      `Trefoil.FixedReturn.relative_isotopy_union_preserving]),
  (`Trefoil.FixedReturn.finite_private_motion, true, #[]),
  (`Trefoil.FixedReturn.finite_private_isotopy, true,
    #[`Trefoil.FixedReturn.finite_private_motion,
      `Trefoil.Intrexagon.FiniteRestoration.image_restored_trace]),
  (`Trefoil.FixedReturn.OrderedWindows.selected_retained_decomposition, true,
    #[`Trefoil.FixedReturn.OrderedWindows.closed_window_avoids_other_open]),
  (`Trefoil.FixedReturn.OrderedWindows.subfamily_prefix_all, true,
    #[`Trefoil.FixedReturn.OrderedWindows.selected_retained_decomposition]),
  (`Trefoil.FixedReturn.OrderedWindows.mixedTrace_empty, true,
    #[`Trefoil.FixedReturn.OrderedWindows.subfamily_prefix_all]),
  (`Trefoil.FixedReturn.OrderedWindows.mixedTrace_univ, true, #[]),
  (`Trefoil.FixedReturn.OrderedWindows.mixedTrace_decomposition, true, #[]),
  (`Trefoil.FixedReturn.graph_cut_arc_inside_room, true, #[]),
  (`Trefoil.FixedReturn.graph_cut_chord_inside_room, true, #[]),
  (`Trefoil.FixedReturn.supported_private_cut_motion, true,
    #[`Trefoil.FixedReturn.restore_supported_active_cut,
      `Trefoil.FixedReturn.relative_isotopy_symm]),
  (`Trefoil.FixedReturn.OrderedWindows.restore_supported_cuts, true,
    #[`Trefoil.FixedReturn.supported_private_cut_motion,
      `Trefoil.FixedReturn.finite_private_isotopy,
      `Trefoil.FixedReturn.graph_cut_arc_inside_room,
      `Trefoil.FixedReturn.graph_cut_chord_inside_room]),
  (`Trefoil.FixedReturn.graphCutData_restrict_terminal, true, #[]),
  (`Trefoil.FixedReturn.prepared_ordered_fixed_return, false,
    #[`Trefoil.FixedReturn.prepared_fixed_return_source_close,
      `Trefoil.ResolvedSweep.orderedWindows,
      `Trefoil.ResolvedSweep.orderedWindows_prefix_zero,
      `Trefoil.ResolvedSweep.orderedWindows_prefix_all,
      `Trefoil.ResolvedSweep.orderedWindows_finished_chords_clear]),
  (`Trefoil.FixedReturn.graphCutData_narrow_left, true, #[]),
  (`Trefoil.FixedReturn.graphCutData_endpoint_interval, true,
    #[`Trefoil.FixedReturn.HeightCoordinates.left_endpoint_interval_ambient,
      `Trefoil.FixedReturn.height_graphs_nearby_ambient]),
  (`Trefoil.FixedReturn.OrderedWindows.narrowLeft_retainedParams, true, #[]),
  (`Trefoil.FixedReturn.OrderedWindows.narrowLeft_prefix_all, true,
    #[`Trefoil.FixedReturn.OrderedWindows.narrowLeft_retainedParams]),
  (`Trefoil.FixedReturn.OrderedWindows.exists_anchored_narrowing, true,
    #[`Trefoil.FixedReturn.graphCutData_endpoint_interval,
      `Trefoil.FixedReturn.graphCutData_narrow_left,
      `Trefoil.FixedReturn.ReturnCenter.choose_cutting_points_with_heights,
      `Trefoil.FixedReturn.finite_private_isotopy,
      `Trefoil.FixedReturn.OrderedWindows.narrowLeft_prefix_all]),
  (`Trefoil.FixedReturn.contact_windows_prepared_opposite, true,
    #[`Trefoil.FixedReturn.private_stage_geometries_near_finite_sites,
      `Trefoil.FixedReturn.OrderedWindows.restore_supported_cuts,
      `Trefoil.FixedReturn.OrderedWindows.subfamily_prefix_all,
      `Trefoil.FixedReturn.contact_windows_private_opposite,
      `Trefoil.FixedReturn.physical_resolutions_equivalent]),
  (`Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted, false,
    #[`Trefoil.FixedReturn.prepared_ordered_fixed_return,
      `Trefoil.Intrexagon.prepared_loss_at_all_scales,
      `Trefoil.FixedReturn.OrderedWindows.exists_anchored_narrowing,
      `Trefoil.FixedReturn.ReturnCenter.choose_cutting_points_with_heights,
      `Trefoil.FixedReturn.contact_windows_prepared_opposite,
      `Trefoil.FixedReturn.OrderedWindows.restore_supported_cuts,
      `Trefoil.FixedReturn.finite_private_isotopy,
      `Trefoil.FixedReturn.contact_windows_private_opposite,
      `Trefoil.FixedReturn.physical_resolutions_equivalent,
      `Trefoil.FixedReturn.original_arc_cone_collision_supplies_hexagon,
      `Trefoil.FixedReturn.closed_corner_collision_supplies_hexagon,
      `Trefoil.FixedReturn.radial_graph_isotopy_closed_shell,
      `Trefoil.Nondevelopable.chamber_trefoil]),
  (`Trefoil.FixedReturn.mainClaim, false,
    #[`Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted,
      `Trefoil.FixedReturn.prepared_ordered_fixed_return,
      `Trefoil.FixedReturn.OrderedWindows.exists_anchored_narrowing,
      `Trefoil.FixedReturn.OrderedWindows.restore_supported_cuts,
      `Trefoil.FixedReturn.contact_windows_private_opposite,
      `Trefoil.FixedReturn.physical_resolutions_equivalent,
      `Trefoil.FixedReturn.original_arc_cone_collision_supplies_hexagon,
      `Trefoil.FixedReturn.closed_corner_collision_supplies_hexagon])
]

set_option maxHeartbeats 12000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := env.checked.get.constants.fold (init := #[]) (fun names name _ =>
    match owningModule? env name with
    | some owner => if selectedModule owner then names.push name else names
    | none => names) |>.qsort Name.lt
  unless roots.size > 0 do throwError "No selected checked declarations were found."
  let modules := env.header.moduleNames.filter selectedModule |>.qsort Name.lt
  for required in requiredModules do
    unless modules.contains required do
      throwError "Required audit module was not imported: {required}"
  let mut moduleCounts : Array Json := #[]
  let mut declarations : Array Json := #[]
  let mut publicTheorems : Array Name := #[]
  for mod in modules do
    let owned := roots.filter (fun name => owningModule? env name == some mod)
    unless owned.size > 0 do throwError "No checked declarations for imported module {mod}"
    moduleCounts := moduleCounts.push (Json.mkObj [
      ("module", toJson mod.toString), ("declarations", toJson owned.size)])
    logInfo m!"AUDIT_MODULE: {mod}; CHECKED_DECLARATIONS: {owned.size}"
  for name in roots do
    let some info := env.checked.get.find? name
      | throwError "Selected declaration missing from the checked environment: {name}"
    if info.isUnsafe then throwError "Unsafe declaration in new modules: {name}"
    if info.isPartial then throwError "Partial declaration in new modules: {name}"
    match info with
    | .axiomInfo _ => throwError "Axiom declaration in new modules: {name}"
    | _ => pure ()
    let owner := (owningModule? env name).getD .anonymous
    declarations := declarations.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("kind", toJson (declarationKind info)), ("private", toJson (isPrivateName name))])
    if info.isTheorem && !isPrivateName name then
      publicTheorems := publicTheorems.push name
      logInfo m!"PUBLIC_THEOREM_TYPE: {name} : {info.type}"
  let (closure,parent) ← match declarationClosure env roots with
    | .ok result => pure result
    | .error error => throwError "{error}"
  let allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : NameSet := {}
  let mut proofModules : NameSet := {}
  for name in closure.toArray do
    let some info := env.checked.get.find? name
      | throwError "Checked closure declaration disappeared: {name}"
    if info.isUnsafe then
      throwError "Unsafe proof dependency: {pathText parent name}"
    if info.isPartial then
      throwError "Partial proof dependency: {pathText parent name}"
    match info with
    | .axiomInfo _ =>
      unless allowedAxioms.contains name do
        throwError "Unapproved axiom dependency: {pathText parent name}"
      axioms := axioms.insert name
    | _ => pure ()
    if forbiddenDependency name then
      throwError "Forbidden old proof dependency: {pathText parent name}"
    if let some mod := owningModule? env name then
      unless externalModule mod do proofModules := proofModules.insert mod
  for forbidden in forbiddenNames do
    logInfo m!"NO_OLD_ENDPOINT_DEPENDENCY: {forbidden}"
  let mut endpointRecords : Array Json := #[]
  for (root,weakPlane,required) in endpointChecks do
    unless roots.contains root do throwError "Audit endpoint is not in the selected modules: {root}"
    let (seen,predecessor) ← match declarationClosure env #[root] with
      | .ok result => pure result
      | .error error => throwError "{error}"
    if weakPlane then
      for name in seen.toArray do
        let user := privateToUserName name
        if user == `Trefoil.OneHole.Extraction.GoodCut ||
            user.toString.startsWith "Trefoil.OneHole.Extraction.GoodCut." then
          throwError "Weak-plane endpoint depends on global GoodCut: {pathText predecessor name}"
      logInfo m!"NO_GLOBAL_GOODCUT_DEPENDENCY: {root}"
    let mut paths : Array Json := #[]
    for target in required do
      unless seen.contains target do
        throwError "Advertised proof dependency absent: {root} -> {target}"
      let path := pathText predecessor target
      paths := paths.push (toJson path)
      logInfo m!"COMPILED_DEPENDENCY_PATH: {path}"
    endpointRecords := endpointRecords.push (Json.mkObj [
      ("name", toJson root.toString), ("dependency_constants", toJson seen.toArray.size),
      ("excludes_global_goodcut", toJson weakPlane), ("required_paths", toJson paths)])
  let summary := Json.mkObj [
    ("status", toJson "CHECKED_DECLARATION_AND_DEPENDENCY_AUDIT_PASS"),
    ("module_count", toJson modules.size), ("modules", toJson moduleCounts),
    ("new_declaration_count", toJson roots.size),
    ("public_theorem_count", toJson publicTheorems.size),
    ("public_theorems", toJson (publicTheorems.map toString)),
    ("declarations", toJson declarations),
    ("dependency_constant_count", toJson closure.toArray.size),
    ("axioms", toJson ((axioms.toArray.qsort Name.lt).map toString)),
    ("new_axioms", toJson (0 : Nat)), ("new_unsafe", toJson (0 : Nat)),
    ("new_partial", toJson (0 : Nat)), ("forbidden_dependencies", toJson (0 : Nat)),
    ("forbidden_names", toJson (forbiddenNames.map toString)),
    ("project_dependency_module_count", toJson proofModules.toArray.size),
    ("project_dependency_modules", toJson ((proofModules.toArray.qsort Name.lt).map toString)),
    ("endpoint_checks", toJson endpointRecords)]
  logInfo m!"FIXED_RETURN_AUDIT_JSON: {summary.compress}"
  logInfo "FIXED_RETURN_AUDIT_PASS"

#print Trefoil.AnalyticKnot
#print Trefoil.HasTrefoilHexagon
#print Trefoil.AmbientIsotopic
#print Trefoil.AmbientIsotopicFixing
#print Trefoil.FixedReturn.AnchoredGoodCut
#print Trefoil.FixedReturn.OriginalArcCut
#print Trefoil.FixedReturn.Pierces
#print Trefoil.FixedReturn.ChordReturnCollision
#print Trefoil.FixedReturn.advancingChord

#print Trefoil.FixedReturn.HeightCoordinates
#print Trefoil.FixedReturn.OrderedWindows
#print Trefoil.FixedReturn.PrivateStageGeometry
#print Trefoil.FixedReturn.ClearedCrossingShell
#print Trefoil.FixedReturn.SupportedWindow
#print Trefoil.FixedReturn.ReturnCenter
#print Trefoil.FixedReturn.PrivateSourceRoom
#print Trefoil.FixedReturn.OrderedWindows.hasTrefoilHexagon_of_private_opposite
#print Trefoil.FixedReturn.contact_windows_private_opposite
#print Trefoil.FixedReturn.contact_windows_protect_previous_chords
#print Trefoil.FixedReturn.exposed_transition_with_generic_returns
#print Trefoil.FixedReturn.prepared_fixed_return_opposite_at_all_scales

#print Trefoil.FixedReturn.prepared_ordered_fixed_return
#print Trefoil.FixedReturn.OrderedWindows.exists_anchored_narrowing
#print Trefoil.FixedReturn.contact_windows_prepared_opposite
#print Trefoil.MainClaim
#print Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted
#print Trefoil.FixedReturn.mainClaim
