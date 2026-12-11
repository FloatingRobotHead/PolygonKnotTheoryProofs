import HopfOneSimplexExtraction
import Lean.Util.FoldConsts

/- Executable inspection of the checked proof terms; not a theorem premise. -/
open Lean Elab Command

private def checkedClosure (env : Environment) (root : Name) : Except String NameSet := Id.run do
  let mut queue : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut index := 0
  seen := seen.insert root
  for _ in [0:200000] do
    if index >= queue.size then return .ok seen
    let name := queue[index]!
    index := index + 1
    match env.checked.get.find? name with
    | none => return .error s!"Missing checked declaration: {name}"
    | some info =>
      match info with
      | .axiomInfo _ =>
        unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
          return .error s!"Unapproved axiom: {name}"
      | _ => pure ()
      for child in info.getUsedConstantsAsSet.toArray do
        unless seen.contains child do
          seen := seen.insert child
          queue := queue.push child
  return .error "Audit traversal exceeded its explicit budget."

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : List Name := [`Trefoil.Hopf.positive_coordinate_pivot,
    `Trefoil.Hopf.first_boundary_coordinates,
    `Trefoil.Hopf.ContinuousRing.compact,
    `Trefoil.Hopf.ContinuousRing.nonempty,
    `Trefoil.Hopf.embeddedSphereSeparates_symm,
    `Trefoil.Hopf.sphereSeparated_embeddedSphereSeparates,
    `Trefoil.Hopf.not_sphereSeparated_of_no_embedded_separator,
    `Trefoil.Hopf.sphereSeparated_pullback,
    `Trefoil.Hopf.radial_hit_from_center,
    `Trefoil.Hopf.continuousRing_radial_hit,
    `Trefoil.Hopf.meets_intrinsicInterior_convexHull,
    `Trefoil.Hopf.continuousRing_mutual_hull_interiors,
    `Trefoil.Hopf.finite_section_coordinates,
    `Trefoil.Hopf.sameRay_of_tendsto,
    `Trefoil.Hopf.reverse_pair_in_direction,
    `Trefoil.Hopf.positiveAxis_norm,
    `Trefoil.Hopf.mapPlane_fixed_ray,
    `Trefoil.Hopf.radial_curve_motion,
    `Trefoil.Hopf.toComplex_ne_zero,
    `Trefoil.Hopf.circleRadius_continuous,
    `Trefoil.Hopf.circleRadius_pos,
    `Trefoil.Hopf.circleRadius_axis,
    `Trefoil.Hopf.radialCurve_circleRadius,
    `Trefoil.Hopf.blueSwap_involutive,
    `Trefoil.Hopf.blueSwap_image_twice,
    `Trefoil.Hopf.redPoint_circle,
    `Trefoil.Hopf.blueSwap_roundCircle,
    `Trefoil.Hopf.round_red_with_spectator,
    `Trefoil.Hopf.hopf_of_radial_profiles,
    `Trefoil.Hopf.disk_gauge_pos,
    `Trefoil.Hopf.diskRadius_positive,
    `Trefoil.Hopf.diskRadius_continuous,
    `Trefoil.Hopf.radialCurve_diskRadius,
    `Trefoil.Hopf.diskRadius_axis,
    `Trefoil.Hopf.hopf_of_normalized_convex_disks,
    `Trefoil.Hopf.affine_image_up_to_reflection,
    `Trefoil.Hopf.mirror_standardHopf,
    `Trefoil.Hopf.affine_standardHopf,
    `Trefoil.Hopf.continuous_affine_space_equiv,
    `Trefoil.Hopf.affine_hopf,
    `Trefoil.Hopf.hopf_of_affine_convex_disks,
    `Trefoil.Hopf.continuous_det3,
    `Trefoil.Hopf.crossing_cramer,
    `Trefoil.Hopf.ratio_positive,
    `Trefoil.Hopf.ratio_less_one,
    `Trefoil.Hopf.crossing_certificate_piercings,
    `Trefoil.Hopf.crossing_core_open,
    `Trefoil.Hopf.crossing_core_certificate,
    `Trefoil.Hopf.crossing_determinant_coordinates,
    `Trefoil.Hopf.crossing_core_at_planar_crossing,
    `Trefoil.Hopf.proper_crossing_neighborhood,
    `Trefoil.Hopf.no_max_at_interior_of_injective,
    `Trefoil.Hopf.ContinuousRing.escape_at_coordinate_max,
    `Trefoil.Hopf.ContinuousRing.escape_at_coordinate_min,
    `Trefoil.Hopf.ContinuousRing.not_subset_real_coordinate,
    `Trefoil.Hopf.coordinate_injective_on_line,
    `Trefoil.Hopf.ContinuousRing.not_contained_in_line,
    `Trefoil.Hopf.mem_affineLine_iff,
    `Trefoil.Hopf.isClosed_affineLine,
    `Trefoil.Hopf.convex_affineLine,
    `Trefoil.Hopf.mem_segment_of_line_coordinate_bounds,
    `Trefoil.Hopf.ContinuousRing.closure_convexHull_remove_line,
    `Trefoil.Hopf.affineSpan_closure_space,
    `Trefoil.Hopf.intrinsicInterior_closure_space,
    `Trefoil.Hopf.intrinsicInterior_eq_of_closure_eq,
    `Trefoil.Hopf.ContinuousRing.intrinsicInterior_convexHull_remove_line,
    `Trefoil.Hopf.exists_beyond_intrinsicInterior,
    `Trefoil.Hopf.ContinuousRing.anchored_positive_support,
    `Trefoil.Hopf.affine_apply_weighted_sum,
    `Trefoil.Hopf.finite_affine_section,
    `Trefoil.Hopf.positive_sum_mem_intrinsicInterior,
    `Trefoil.Hopf.sum_smul_sub,
    `Trefoil.Hopf.affine_relation_of_dependent_differences,
    `Trefoil.Hopf.independent_after_pivot,
    `Trefoil.Hopf.anchored_independent_reduction,
    `Trefoil.Hopf.affineIndependent_with_anchor,
    `Trefoil.Hopf.support_card_at_least_two,
    `Trefoil.Hopf.ContinuousRing.anchored_simplex_support,
    `Trefoil.Hopf.ContinuousRing.anchored_triangle_or_tetrahedron,
    `Trefoil.Hopf.ContinuousRing.anchored_triangle,
    `Trefoil.Hopf.barycentricChart_exists,
    `Trefoil.Hopf.BarycentricChart.continuous,
    `Trefoil.Hopf.BarycentricChart.vertex,
    `Trefoil.Hopf.BarycentricChart.nonneg_of_mem_convexHull,
    `Trefoil.Hopf.BarycentricChart.positive_iff_intrinsicInterior,
    `Trefoil.Hopf.BarycentricChart.independent,
    `Trefoil.Hopf.barycentricChart_of_vertices,
    `Trefoil.Hopf.replacementMap_self,
    `Trefoil.Hopf.replacementMap_single,
    `Trefoil.Hopf.replacementMap_identity,
    `Trefoil.Hopf.replacementMap_at,
    `Trefoil.Hopf.replacementMap_sum,
    `Trefoil.Hopf.sum_smul_update,
    `Trefoil.Hopf.replacementMap_reconstruct,
    `Trefoil.Hopf.replacementChart_exists,
    `Trefoil.Hopf.replacement_independent,
    `Trefoil.Hopf.replacement_span_mem,
    `Trefoil.Hopf.BarycentricChart.not_intrinsicFrontier_of_nonzero,
    `Trefoil.Hopf.continuousAt_replacement_coordinate,
    `Trefoil.Hopf.eventually_positive_vertex_replacement,
    `Trefoil.Hopf.ContinuousRing.extend_edge_and_escape,
    `Trefoil.Hopf.positive_triangle_enlarge_edge,
    `Trefoil.Hopf.open_edge_enlarge,
    `Trefoil.Hopf.triangle_zero_coordinate_mem_line,
    `Trefoil.Hopf.ContinuousRing.perturb_boundary_edge,
    `Trefoil.Hopf.affineLine_smul_direction,
    `Trefoil.Hopf.BarycentricChart.coord_edge,
    `Trefoil.Hopf.positiveTriangle_intrinsicInterior,
    `Trefoil.Hopf.ContinuousRing.avoid_open_edge_boundary,
    `Trefoil.Hopf.ContinuousRing.punctured_closure,
    `Trefoil.Hopf.ContinuousRing.move_vertex_off_point,
    `Trefoil.Hopf.triangle_boundary_open_edge,
    `Trefoil.Hopf.ContinuousRing.avoid_reindexed_open_edge,
    `Trefoil.Hopf.ContinuousRing.avoid_boundary_nonvertex,
    `Trefoil.Hopf.ContinuousRing.avoid_triangle_boundary,
    `Trefoil.Hopf.triangle_spans_planar_ring,
    `Trefoil.Hopf.ContinuousRing.anchored_triangle_avoiding_boundary,
    `Trefoil.Hopf.continuous_nonsplit_mutual_simplices,
    `Trefoil.Hopf.continuous_nonsplit_planar_triangle,
    `Trefoil.Hopf.BarycentricChart.mem_convexHull_iff,
    `Trefoil.Hopf.BarycentricChart.frontier_iff,
    `Trefoil.Hopf.simplex_first_boundary_hit,
    `Trefoil.Hopf.section_produces_mutual_piercings,
    `Trefoil.Hopf.det3_add_left,
    `Trefoil.Hopf.det3_smul_left,
    `Trefoil.Hopf.det3_add_right,
    `Trefoil.Hopf.det3_smul_right,
    `Trefoil.Hopf.det3_swap_left,
    `Trefoil.Hopf.det3_self_left,
    `Trefoil.Hopf.det3_self_outer,
    `Trefoil.Hopf.det3_zero_left,
    `Trefoil.Hopf.det3_zero_right,
    `Trefoil.Hopf.triangle_independent_of_det,
    `Trefoil.Hopf.openBase_intrinsicFrontier,
    `Trefoil.Hopf.crossing_certificate_geometric,
    `Trefoil.Hopf.intrinsicInterior_linear_image,
    `Trefoil.Hopf.intrinsicFrontier_linear_image,
    `Trefoil.Hopf.intrinsicInterior_eq_interior_of_span_top,
    `Trefoil.Hopf.intrinsicFrontier_eq_frontier_of_span_top,
    `Trefoil.Hopf.redLinear_injective,
    `Trefoil.Hopf.plane_triangle_span,
    `Trefoil.Hopf.affine_red_hull,
    `Trefoil.Hopf.affine_blue_hull,
    `Trefoil.Hopf.hopf_of_triangle_frame,
    `Trefoil.Hopf.threeFrameLinear_injective,
    `Trefoil.Hopf.threeFrame_apply,
    `Trefoil.Hopf.supporting_triangle_frame,
    `Trefoil.Hopf.hopf_of_frame_piercings,
    `Trefoil.Hopf.hopf_of_transverse_base_piercings,
    `Trefoil.Hopf.crossing_certificate_hopf,
    `Trefoil.Hopf.endpoint_determinant,
    `Trefoil.Hopf.update_endpoint_determinant,
    `Trefoil.Hopf.original_endpoint_perturbation,
    `Trefoil.Hopf.proper_crossing_hopf_neighborhood,
    `Trefoil.Hopf.closedBase_intrinsicFrontier,
    `Trefoil.Hopf.hopf_of_closed_base_piercings,
    `Trefoil.Hopf.triangle_not_collinear,
    `Trefoil.Hopf.triangle_has_transverse_vector,
    `Trefoil.Hopf.triangle_height_zero,
    `Trefoil.Hopf.mem_triangle_plane_of_height_zero,
    `Trefoil.Hopf.transverse_of_mutual_plane_points,
    `Trefoil.Hopf.positiveTriangle_of_intrinsicInterior,
    `Trefoil.Hopf.triangle_boundary_closed_edge,
    `Trefoil.Hopf.reindex_boundary_base,
    `Trefoil.Hopf.mutual_piercings_hopf,
    `Trefoil.Hopf.section_produces_hopf,
    `Trefoil.Hopf.reverse_pair_with_approximants,
    `Trefoil.Hopf.reverse_approximation_determinant,
    `Trefoil.Hopf.hopf_from_reverse_approximants,
    `Trefoil.Hopf.planar_positive_multiple,
    `Trefoil.Hopf.path_level_hit,
    `Trefoil.Hopf.forward_window_of_planar_paths,
    `Trefoil.Hopf.inscribed_hopf_of_certificate,
    `Trefoil.Hopf.straddles_mul,
    `Trefoil.Hopf.horizontal_determinant,
    `Trefoil.Hopf.planar_argument_determinant,
    `Trefoil.Hopf.forward_window_nonzero,
    `Trefoil.Hopf.forward_window_determinant_straddles,
    `Trefoil.Hopf.hopf_from_planar_forward_window,
    `Trefoil.Hopf.straddles_choose_opposite,
    `Trefoil.Hopf.source_signs_from_offplane_closure,
    `Trefoil.Hopf.endpoint_factor_ne_zero,
    `Trefoil.Hopf.hopf_from_straddled_crossing_offplane,
    `Trefoil.Hopf.straddled_crossing_hopf_or_planar_neighborhoods,
    `Trefoil.Hopf.planarCross_sub_right,
    `Trefoil.Hopf.planarCross_chord,
    `Trefoil.Hopf.strict_between_convex_values,
    `Trefoil.Hopf.third_fraction_avoids_zero,
    `Trefoil.Hopf.choose_transverse_chord_direction,
    `Trefoil.Hopf.forward_window_of_planar_arcs,
    `Trefoil.Hopf.hopf_from_planar_arcs,
    `Trefoil.Hopf.ContinuousRing.local_arc,
    `Trefoil.Hopf.planar_common_zeros,
    `Trefoil.Hopf.planar_chords_geometry,
    `Trefoil.Hopf.positive_gap_neighborhoods,
    `Trefoil.Hopf.hopf_from_three_planar_neighborhoods,
    `Trefoil.Hopf.hopf_from_horizontal_straddled_crossing,
    `Trefoil.Hopf.ContinuousRing.mapHomeomorph_carrier,
    `Trefoil.Hopf.inscribed_hopf_affine_image,
    `Trefoil.Hopf.hopf_from_straddled_crossing,
    `Trefoil.Hopf.continuousRing_straddled_crossing_hopf,
    `Trefoil.Hopf.triangle_independent_of_section,
    `Trefoil.Hopf.vertex_opposite_edge_open_section,
    `Trefoil.Hopf.adjacent_edges_open_section,
    `Trefoil.Hopf.triangle_height_zero_of_span,
    `Trefoil.Hopf.triangle_span_of_height_zero,
    `Trefoil.Hopf.inscribed_hopf_of_section,
    `Trefoil.Hopf.inscribed_hopf_vertex_section,
    `Trefoil.Hopf.ContinuousRing.anchored_finite_support,
    `Trefoil.Hopf.affine_nonneg_on_hull,
    `Trefoil.Hopf.affine_nonpos_on_hull,
    `Trefoil.Hopf.source_straddles_at_hull_interior,
    `Trefoil.Hopf.spatial_source_straddles,
    `Trefoil.Hopf.triangle_independent_off_line,
    `Trefoil.Hopf.spatial_anchors_crossing_hopf,
    `Trefoil.Hopf.triangle_exit_anchor_edge,
    `Trefoil.Hopf.affine_apply_blend,
    `Trefoil.Hopf.affine_zero_on_line,
    `Trefoil.Hopf.openBase_of_opposite_height,
    `Trefoil.Hopf.spatial_blue_triangle_hopf,
    `Trefoil.Hopf.InscribedHopfTriangles.symm,
    `Trefoil.Hopf.affine_zero_on_span,
    `Trefoil.Hopf.height_chord_cut,
    `Trefoil.Hopf.ContinuousRing.positive_point_off_height_line,
    `Trefoil.Hopf.ContinuousRing.height_chord_avoids_anchor,
    `Trefoil.Hopf.planar_nonsplit_straddles,
    `Trefoil.Hopf.triangleHeight_nontrivial,
    `Trefoil.Hopf.inscribed_hopf_edge_vertex_section,
    `Trefoil.Hopf.continuous_nonsplit_planar_hopf,
    `Trefoil.Hopf.inOpenBase_symm,
    `Trefoil.Hopf.open_chord_avoids_anchor,
    `Trefoil.Hopf.triangle_boundary_anchor_edge,
    `Trefoil.Hopf.tetrahedron_face_chart,
    `Trefoil.Hopf.tetrahedron_affine_span,
    `Trefoil.Hopf.tetrahedron_face_span,
    `Trefoil.Hopf.inscribed_hopf_adjacent_section,
    `Trefoil.Hopf.positive_base_weight_of_zero_height,
    `Trefoil.Hopf.spatial_face_boundary_hopf,
    `Trefoil.Hopf.spatial_face_interior_hopf,
    `Trefoil.Hopf.spatial_blue_tetrahedron_hopf,
    `Trefoil.Hopf.ContinuousRing.spatial_or_planar,
    `Trefoil.Hopf.continuous_hopf_triangles,
    `Trefoil.Hopf.continuous_hopf_six_points,
    `Trefoil.Hopf.continuous_embeddings_hopf]
  for root in roots do
    let seen ← match checkedClosure env root with
      | .ok seen => pure seen
      | .error message => throwError "{message}"
    for name in seen.toArray do
      if name.toString.startsWith "Trefoil.Intrexagon." then
        throwError "Unexpected Intrexagon theorem dependency: {name}"
    logInfo m!"PASS {root}: {seen.toArray.size} checked dependencies; standard axioms only."



#print Trefoil.Hopf.ContinuousRing
#print Trefoil.Hopf.EmbeddedSphereSeparates
#print Trefoil.Hopf.AnchoredInscribedSimplex

#check Trefoil.Hopf.positive_coordinate_pivot
#print axioms Trefoil.Hopf.positive_coordinate_pivot

#check Trefoil.Hopf.first_boundary_coordinates
#print axioms Trefoil.Hopf.first_boundary_coordinates

#check Trefoil.Hopf.ContinuousRing.compact
#print axioms Trefoil.Hopf.ContinuousRing.compact

#check Trefoil.Hopf.ContinuousRing.nonempty
#print axioms Trefoil.Hopf.ContinuousRing.nonempty

#check Trefoil.Hopf.embeddedSphereSeparates_symm
#print axioms Trefoil.Hopf.embeddedSphereSeparates_symm

#check Trefoil.Hopf.sphereSeparated_embeddedSphereSeparates
#print axioms Trefoil.Hopf.sphereSeparated_embeddedSphereSeparates

#check Trefoil.Hopf.not_sphereSeparated_of_no_embedded_separator
#print axioms Trefoil.Hopf.not_sphereSeparated_of_no_embedded_separator

#check Trefoil.Hopf.sphereSeparated_pullback
#print axioms Trefoil.Hopf.sphereSeparated_pullback

#check Trefoil.Hopf.radial_hit_from_center
#print axioms Trefoil.Hopf.radial_hit_from_center

#check Trefoil.Hopf.continuousRing_radial_hit
#print axioms Trefoil.Hopf.continuousRing_radial_hit

#check Trefoil.Hopf.meets_intrinsicInterior_convexHull
#print axioms Trefoil.Hopf.meets_intrinsicInterior_convexHull

#check Trefoil.Hopf.continuousRing_mutual_hull_interiors
#print axioms Trefoil.Hopf.continuousRing_mutual_hull_interiors

#check Trefoil.Hopf.finite_section_coordinates
#print axioms Trefoil.Hopf.finite_section_coordinates

#check Trefoil.Hopf.sameRay_of_tendsto
#print axioms Trefoil.Hopf.sameRay_of_tendsto

#check Trefoil.Hopf.reverse_pair_in_direction
#print axioms Trefoil.Hopf.reverse_pair_in_direction

#check Trefoil.Hopf.positiveAxis_norm
#print axioms Trefoil.Hopf.positiveAxis_norm

#check Trefoil.Hopf.mapPlane_fixed_ray
#print axioms Trefoil.Hopf.mapPlane_fixed_ray

#check Trefoil.Hopf.radial_curve_motion
#print axioms Trefoil.Hopf.radial_curve_motion

#check Trefoil.Hopf.toComplex_ne_zero
#print axioms Trefoil.Hopf.toComplex_ne_zero

#check Trefoil.Hopf.circleRadius_continuous
#print axioms Trefoil.Hopf.circleRadius_continuous

#check Trefoil.Hopf.circleRadius_pos
#print axioms Trefoil.Hopf.circleRadius_pos

#check Trefoil.Hopf.circleRadius_axis
#print axioms Trefoil.Hopf.circleRadius_axis

#check Trefoil.Hopf.radialCurve_circleRadius
#print axioms Trefoil.Hopf.radialCurve_circleRadius

#check Trefoil.Hopf.blueSwap_involutive
#print axioms Trefoil.Hopf.blueSwap_involutive

#check Trefoil.Hopf.blueSwap_image_twice
#print axioms Trefoil.Hopf.blueSwap_image_twice

#check Trefoil.Hopf.redPoint_circle
#print axioms Trefoil.Hopf.redPoint_circle

#check Trefoil.Hopf.blueSwap_roundCircle
#print axioms Trefoil.Hopf.blueSwap_roundCircle

#check Trefoil.Hopf.round_red_with_spectator
#print axioms Trefoil.Hopf.round_red_with_spectator

#check Trefoil.Hopf.hopf_of_radial_profiles
#print axioms Trefoil.Hopf.hopf_of_radial_profiles

#check Trefoil.Hopf.disk_gauge_pos
#print axioms Trefoil.Hopf.disk_gauge_pos

#check Trefoil.Hopf.diskRadius_positive
#print axioms Trefoil.Hopf.diskRadius_positive

#check Trefoil.Hopf.diskRadius_continuous
#print axioms Trefoil.Hopf.diskRadius_continuous

#check Trefoil.Hopf.radialCurve_diskRadius
#print axioms Trefoil.Hopf.radialCurve_diskRadius

#check Trefoil.Hopf.diskRadius_axis
#print axioms Trefoil.Hopf.diskRadius_axis

#check Trefoil.Hopf.hopf_of_normalized_convex_disks
#print axioms Trefoil.Hopf.hopf_of_normalized_convex_disks

#check Trefoil.Hopf.affine_image_up_to_reflection
#print axioms Trefoil.Hopf.affine_image_up_to_reflection

#check Trefoil.Hopf.mirror_standardHopf
#print axioms Trefoil.Hopf.mirror_standardHopf

#check Trefoil.Hopf.affine_standardHopf
#print axioms Trefoil.Hopf.affine_standardHopf

#check Trefoil.Hopf.continuous_affine_space_equiv
#print axioms Trefoil.Hopf.continuous_affine_space_equiv

#check Trefoil.Hopf.affine_hopf
#print axioms Trefoil.Hopf.affine_hopf

#check Trefoil.Hopf.hopf_of_affine_convex_disks
#print axioms Trefoil.Hopf.hopf_of_affine_convex_disks

#check Trefoil.Hopf.continuous_det3
#print axioms Trefoil.Hopf.continuous_det3

#check Trefoil.Hopf.crossing_cramer
#print axioms Trefoil.Hopf.crossing_cramer

#check Trefoil.Hopf.ratio_positive
#print axioms Trefoil.Hopf.ratio_positive

#check Trefoil.Hopf.ratio_less_one
#print axioms Trefoil.Hopf.ratio_less_one

#check Trefoil.Hopf.crossing_certificate_piercings
#print axioms Trefoil.Hopf.crossing_certificate_piercings

#check Trefoil.Hopf.crossing_core_open
#print axioms Trefoil.Hopf.crossing_core_open

#check Trefoil.Hopf.crossing_core_certificate
#print axioms Trefoil.Hopf.crossing_core_certificate

#check Trefoil.Hopf.crossing_determinant_coordinates
#print axioms Trefoil.Hopf.crossing_determinant_coordinates

#check Trefoil.Hopf.crossing_core_at_planar_crossing
#print axioms Trefoil.Hopf.crossing_core_at_planar_crossing

#check Trefoil.Hopf.proper_crossing_neighborhood
#print axioms Trefoil.Hopf.proper_crossing_neighborhood

#check Trefoil.Hopf.no_max_at_interior_of_injective
#print axioms Trefoil.Hopf.no_max_at_interior_of_injective

#check Trefoil.Hopf.ContinuousRing.escape_at_coordinate_max
#print axioms Trefoil.Hopf.ContinuousRing.escape_at_coordinate_max

#check Trefoil.Hopf.ContinuousRing.escape_at_coordinate_min
#print axioms Trefoil.Hopf.ContinuousRing.escape_at_coordinate_min

#check Trefoil.Hopf.ContinuousRing.not_subset_real_coordinate
#print axioms Trefoil.Hopf.ContinuousRing.not_subset_real_coordinate

#check Trefoil.Hopf.coordinate_injective_on_line
#print axioms Trefoil.Hopf.coordinate_injective_on_line

#check Trefoil.Hopf.ContinuousRing.not_contained_in_line
#print axioms Trefoil.Hopf.ContinuousRing.not_contained_in_line

#check Trefoil.Hopf.mem_affineLine_iff
#print axioms Trefoil.Hopf.mem_affineLine_iff

#check Trefoil.Hopf.isClosed_affineLine
#print axioms Trefoil.Hopf.isClosed_affineLine

#check Trefoil.Hopf.convex_affineLine
#print axioms Trefoil.Hopf.convex_affineLine

#check Trefoil.Hopf.mem_segment_of_line_coordinate_bounds
#print axioms Trefoil.Hopf.mem_segment_of_line_coordinate_bounds

#check Trefoil.Hopf.ContinuousRing.closure_convexHull_remove_line
#print axioms Trefoil.Hopf.ContinuousRing.closure_convexHull_remove_line

#check Trefoil.Hopf.affineSpan_closure_space
#print axioms Trefoil.Hopf.affineSpan_closure_space

#check Trefoil.Hopf.intrinsicInterior_closure_space
#print axioms Trefoil.Hopf.intrinsicInterior_closure_space

#check Trefoil.Hopf.intrinsicInterior_eq_of_closure_eq
#print axioms Trefoil.Hopf.intrinsicInterior_eq_of_closure_eq

#check Trefoil.Hopf.ContinuousRing.intrinsicInterior_convexHull_remove_line
#print axioms Trefoil.Hopf.ContinuousRing.intrinsicInterior_convexHull_remove_line

#check Trefoil.Hopf.exists_beyond_intrinsicInterior
#print axioms Trefoil.Hopf.exists_beyond_intrinsicInterior

#check Trefoil.Hopf.ContinuousRing.anchored_positive_support
#print axioms Trefoil.Hopf.ContinuousRing.anchored_positive_support

#check Trefoil.Hopf.affine_apply_weighted_sum
#print axioms Trefoil.Hopf.affine_apply_weighted_sum

#check Trefoil.Hopf.finite_affine_section
#print axioms Trefoil.Hopf.finite_affine_section

#check Trefoil.Hopf.positive_sum_mem_intrinsicInterior
#print axioms Trefoil.Hopf.positive_sum_mem_intrinsicInterior

#check Trefoil.Hopf.sum_smul_sub
#print axioms Trefoil.Hopf.sum_smul_sub

#check Trefoil.Hopf.affine_relation_of_dependent_differences
#print axioms Trefoil.Hopf.affine_relation_of_dependent_differences

#check Trefoil.Hopf.independent_after_pivot
#print axioms Trefoil.Hopf.independent_after_pivot

#check Trefoil.Hopf.anchored_independent_reduction
#print axioms Trefoil.Hopf.anchored_independent_reduction

#check Trefoil.Hopf.affineIndependent_with_anchor
#print axioms Trefoil.Hopf.affineIndependent_with_anchor

#check Trefoil.Hopf.support_card_at_least_two
#print axioms Trefoil.Hopf.support_card_at_least_two

#check Trefoil.Hopf.ContinuousRing.anchored_simplex_support
#print axioms Trefoil.Hopf.ContinuousRing.anchored_simplex_support

#check Trefoil.Hopf.ContinuousRing.anchored_triangle_or_tetrahedron
#print axioms Trefoil.Hopf.ContinuousRing.anchored_triangle_or_tetrahedron

#check Trefoil.Hopf.ContinuousRing.anchored_triangle
#print axioms Trefoil.Hopf.ContinuousRing.anchored_triangle

#check Trefoil.Hopf.barycentricChart_exists
#print axioms Trefoil.Hopf.barycentricChart_exists

#check Trefoil.Hopf.BarycentricChart.continuous
#print axioms Trefoil.Hopf.BarycentricChart.continuous

#check Trefoil.Hopf.BarycentricChart.vertex
#print axioms Trefoil.Hopf.BarycentricChart.vertex

#check Trefoil.Hopf.BarycentricChart.nonneg_of_mem_convexHull
#print axioms Trefoil.Hopf.BarycentricChart.nonneg_of_mem_convexHull

#check Trefoil.Hopf.BarycentricChart.positive_iff_intrinsicInterior
#print axioms Trefoil.Hopf.BarycentricChart.positive_iff_intrinsicInterior

#check Trefoil.Hopf.BarycentricChart.independent
#print axioms Trefoil.Hopf.BarycentricChart.independent

#check Trefoil.Hopf.barycentricChart_of_vertices
#print axioms Trefoil.Hopf.barycentricChart_of_vertices

#check Trefoil.Hopf.replacementMap_self
#print axioms Trefoil.Hopf.replacementMap_self

#check Trefoil.Hopf.replacementMap_single
#print axioms Trefoil.Hopf.replacementMap_single

#check Trefoil.Hopf.replacementMap_identity
#print axioms Trefoil.Hopf.replacementMap_identity

#check Trefoil.Hopf.replacementMap_at
#print axioms Trefoil.Hopf.replacementMap_at

#check Trefoil.Hopf.replacementMap_sum
#print axioms Trefoil.Hopf.replacementMap_sum

#check Trefoil.Hopf.sum_smul_update
#print axioms Trefoil.Hopf.sum_smul_update

#check Trefoil.Hopf.replacementMap_reconstruct
#print axioms Trefoil.Hopf.replacementMap_reconstruct

#check Trefoil.Hopf.replacementChart_exists
#print axioms Trefoil.Hopf.replacementChart_exists

#check Trefoil.Hopf.replacement_independent
#print axioms Trefoil.Hopf.replacement_independent

#check Trefoil.Hopf.replacement_span_mem
#print axioms Trefoil.Hopf.replacement_span_mem

#check Trefoil.Hopf.BarycentricChart.not_intrinsicFrontier_of_nonzero
#print axioms Trefoil.Hopf.BarycentricChart.not_intrinsicFrontier_of_nonzero

#check Trefoil.Hopf.continuousAt_replacement_coordinate
#print axioms Trefoil.Hopf.continuousAt_replacement_coordinate

#check Trefoil.Hopf.eventually_positive_vertex_replacement
#print axioms Trefoil.Hopf.eventually_positive_vertex_replacement

#check Trefoil.Hopf.ContinuousRing.extend_edge_and_escape
#print axioms Trefoil.Hopf.ContinuousRing.extend_edge_and_escape

#check Trefoil.Hopf.positive_triangle_enlarge_edge
#print axioms Trefoil.Hopf.positive_triangle_enlarge_edge

#check Trefoil.Hopf.open_edge_enlarge
#print axioms Trefoil.Hopf.open_edge_enlarge

#check Trefoil.Hopf.triangle_zero_coordinate_mem_line
#print axioms Trefoil.Hopf.triangle_zero_coordinate_mem_line

#check Trefoil.Hopf.ContinuousRing.perturb_boundary_edge
#print axioms Trefoil.Hopf.ContinuousRing.perturb_boundary_edge

#check Trefoil.Hopf.affineLine_smul_direction
#print axioms Trefoil.Hopf.affineLine_smul_direction

#check Trefoil.Hopf.BarycentricChart.coord_edge
#print axioms Trefoil.Hopf.BarycentricChart.coord_edge

#check Trefoil.Hopf.positiveTriangle_intrinsicInterior
#print axioms Trefoil.Hopf.positiveTriangle_intrinsicInterior

#check Trefoil.Hopf.ContinuousRing.avoid_open_edge_boundary
#print axioms Trefoil.Hopf.ContinuousRing.avoid_open_edge_boundary

#check Trefoil.Hopf.ContinuousRing.punctured_closure
#print axioms Trefoil.Hopf.ContinuousRing.punctured_closure

#check Trefoil.Hopf.ContinuousRing.move_vertex_off_point
#print axioms Trefoil.Hopf.ContinuousRing.move_vertex_off_point

#check Trefoil.Hopf.triangle_boundary_open_edge
#print axioms Trefoil.Hopf.triangle_boundary_open_edge

#check Trefoil.Hopf.ContinuousRing.avoid_reindexed_open_edge
#print axioms Trefoil.Hopf.ContinuousRing.avoid_reindexed_open_edge

#check Trefoil.Hopf.ContinuousRing.avoid_boundary_nonvertex
#print axioms Trefoil.Hopf.ContinuousRing.avoid_boundary_nonvertex

#check Trefoil.Hopf.ContinuousRing.avoid_triangle_boundary
#print axioms Trefoil.Hopf.ContinuousRing.avoid_triangle_boundary

#check Trefoil.Hopf.triangle_spans_planar_ring
#print axioms Trefoil.Hopf.triangle_spans_planar_ring

#check Trefoil.Hopf.ContinuousRing.anchored_triangle_avoiding_boundary
#print axioms Trefoil.Hopf.ContinuousRing.anchored_triangle_avoiding_boundary

#check Trefoil.Hopf.continuous_nonsplit_mutual_simplices
#print axioms Trefoil.Hopf.continuous_nonsplit_mutual_simplices

#check Trefoil.Hopf.continuous_nonsplit_planar_triangle
#print axioms Trefoil.Hopf.continuous_nonsplit_planar_triangle

#check Trefoil.Hopf.BarycentricChart.mem_convexHull_iff
#print axioms Trefoil.Hopf.BarycentricChart.mem_convexHull_iff

#check Trefoil.Hopf.BarycentricChart.frontier_iff
#print axioms Trefoil.Hopf.BarycentricChart.frontier_iff

#check Trefoil.Hopf.simplex_first_boundary_hit
#print axioms Trefoil.Hopf.simplex_first_boundary_hit

#check Trefoil.Hopf.section_produces_mutual_piercings
#print axioms Trefoil.Hopf.section_produces_mutual_piercings

#check Trefoil.Hopf.det3_add_left
#print axioms Trefoil.Hopf.det3_add_left

#check Trefoil.Hopf.det3_smul_left
#print axioms Trefoil.Hopf.det3_smul_left

#check Trefoil.Hopf.det3_add_right
#print axioms Trefoil.Hopf.det3_add_right

#check Trefoil.Hopf.det3_smul_right
#print axioms Trefoil.Hopf.det3_smul_right

#check Trefoil.Hopf.det3_swap_left
#print axioms Trefoil.Hopf.det3_swap_left

#check Trefoil.Hopf.det3_self_left
#print axioms Trefoil.Hopf.det3_self_left

#check Trefoil.Hopf.det3_self_outer
#print axioms Trefoil.Hopf.det3_self_outer

#check Trefoil.Hopf.det3_zero_left
#print axioms Trefoil.Hopf.det3_zero_left

#check Trefoil.Hopf.det3_zero_right
#print axioms Trefoil.Hopf.det3_zero_right

#check Trefoil.Hopf.triangle_independent_of_det
#print axioms Trefoil.Hopf.triangle_independent_of_det

#check Trefoil.Hopf.openBase_intrinsicFrontier
#print axioms Trefoil.Hopf.openBase_intrinsicFrontier

#check Trefoil.Hopf.crossing_certificate_geometric
#print axioms Trefoil.Hopf.crossing_certificate_geometric

#check Trefoil.Hopf.intrinsicInterior_linear_image
#print axioms Trefoil.Hopf.intrinsicInterior_linear_image

#check Trefoil.Hopf.intrinsicFrontier_linear_image
#print axioms Trefoil.Hopf.intrinsicFrontier_linear_image

#check Trefoil.Hopf.intrinsicInterior_eq_interior_of_span_top
#print axioms Trefoil.Hopf.intrinsicInterior_eq_interior_of_span_top

#check Trefoil.Hopf.intrinsicFrontier_eq_frontier_of_span_top
#print axioms Trefoil.Hopf.intrinsicFrontier_eq_frontier_of_span_top

#check Trefoil.Hopf.redLinear_injective
#print axioms Trefoil.Hopf.redLinear_injective

#check Trefoil.Hopf.plane_triangle_span
#print axioms Trefoil.Hopf.plane_triangle_span

#check Trefoil.Hopf.affine_red_hull
#print axioms Trefoil.Hopf.affine_red_hull

#check Trefoil.Hopf.affine_blue_hull
#print axioms Trefoil.Hopf.affine_blue_hull

#check Trefoil.Hopf.hopf_of_triangle_frame
#print axioms Trefoil.Hopf.hopf_of_triangle_frame

#check Trefoil.Hopf.threeFrameLinear_injective
#print axioms Trefoil.Hopf.threeFrameLinear_injective

#check Trefoil.Hopf.threeFrame_apply
#print axioms Trefoil.Hopf.threeFrame_apply

#check Trefoil.Hopf.supporting_triangle_frame
#print axioms Trefoil.Hopf.supporting_triangle_frame

#check Trefoil.Hopf.hopf_of_frame_piercings
#print axioms Trefoil.Hopf.hopf_of_frame_piercings

#check Trefoil.Hopf.hopf_of_transverse_base_piercings
#print axioms Trefoil.Hopf.hopf_of_transverse_base_piercings

#check Trefoil.Hopf.crossing_certificate_hopf
#print axioms Trefoil.Hopf.crossing_certificate_hopf

#check Trefoil.Hopf.endpoint_determinant
#print axioms Trefoil.Hopf.endpoint_determinant

#check Trefoil.Hopf.update_endpoint_determinant
#print axioms Trefoil.Hopf.update_endpoint_determinant

#check Trefoil.Hopf.original_endpoint_perturbation
#print axioms Trefoil.Hopf.original_endpoint_perturbation

#check Trefoil.Hopf.proper_crossing_hopf_neighborhood
#print axioms Trefoil.Hopf.proper_crossing_hopf_neighborhood

#check Trefoil.Hopf.closedBase_intrinsicFrontier
#print axioms Trefoil.Hopf.closedBase_intrinsicFrontier

#check Trefoil.Hopf.hopf_of_closed_base_piercings
#print axioms Trefoil.Hopf.hopf_of_closed_base_piercings

#check Trefoil.Hopf.triangle_not_collinear
#print axioms Trefoil.Hopf.triangle_not_collinear

#check Trefoil.Hopf.triangle_has_transverse_vector
#print axioms Trefoil.Hopf.triangle_has_transverse_vector

#check Trefoil.Hopf.triangle_height_zero
#print axioms Trefoil.Hopf.triangle_height_zero

#check Trefoil.Hopf.mem_triangle_plane_of_height_zero
#print axioms Trefoil.Hopf.mem_triangle_plane_of_height_zero

#check Trefoil.Hopf.transverse_of_mutual_plane_points
#print axioms Trefoil.Hopf.transverse_of_mutual_plane_points

#check Trefoil.Hopf.positiveTriangle_of_intrinsicInterior
#print axioms Trefoil.Hopf.positiveTriangle_of_intrinsicInterior

#check Trefoil.Hopf.triangle_boundary_closed_edge
#print axioms Trefoil.Hopf.triangle_boundary_closed_edge

#check Trefoil.Hopf.reindex_boundary_base
#print axioms Trefoil.Hopf.reindex_boundary_base

#check Trefoil.Hopf.mutual_piercings_hopf
#print axioms Trefoil.Hopf.mutual_piercings_hopf

#check Trefoil.Hopf.section_produces_hopf
#print axioms Trefoil.Hopf.section_produces_hopf

#check Trefoil.Hopf.reverse_pair_with_approximants
#print axioms Trefoil.Hopf.reverse_pair_with_approximants

#check Trefoil.Hopf.reverse_approximation_determinant
#print axioms Trefoil.Hopf.reverse_approximation_determinant

#check Trefoil.Hopf.hopf_from_reverse_approximants
#print axioms Trefoil.Hopf.hopf_from_reverse_approximants

#check Trefoil.Hopf.planar_positive_multiple
#print axioms Trefoil.Hopf.planar_positive_multiple

#check Trefoil.Hopf.path_level_hit
#print axioms Trefoil.Hopf.path_level_hit

#check Trefoil.Hopf.forward_window_of_planar_paths
#print axioms Trefoil.Hopf.forward_window_of_planar_paths

#check Trefoil.Hopf.inscribed_hopf_of_certificate
#print axioms Trefoil.Hopf.inscribed_hopf_of_certificate

#check Trefoil.Hopf.straddles_mul
#print axioms Trefoil.Hopf.straddles_mul

#check Trefoil.Hopf.horizontal_determinant
#print axioms Trefoil.Hopf.horizontal_determinant

#check Trefoil.Hopf.planar_argument_determinant
#print axioms Trefoil.Hopf.planar_argument_determinant

#check Trefoil.Hopf.forward_window_nonzero
#print axioms Trefoil.Hopf.forward_window_nonzero

#check Trefoil.Hopf.forward_window_determinant_straddles
#print axioms Trefoil.Hopf.forward_window_determinant_straddles

#check Trefoil.Hopf.hopf_from_planar_forward_window
#print axioms Trefoil.Hopf.hopf_from_planar_forward_window

#check Trefoil.Hopf.straddles_choose_opposite
#print axioms Trefoil.Hopf.straddles_choose_opposite

#check Trefoil.Hopf.source_signs_from_offplane_closure
#print axioms Trefoil.Hopf.source_signs_from_offplane_closure

#check Trefoil.Hopf.endpoint_factor_ne_zero
#print axioms Trefoil.Hopf.endpoint_factor_ne_zero

#check Trefoil.Hopf.hopf_from_straddled_crossing_offplane
#print axioms Trefoil.Hopf.hopf_from_straddled_crossing_offplane

#check Trefoil.Hopf.straddled_crossing_hopf_or_planar_neighborhoods
#print axioms Trefoil.Hopf.straddled_crossing_hopf_or_planar_neighborhoods

#check Trefoil.Hopf.planarCross_sub_right
#print axioms Trefoil.Hopf.planarCross_sub_right

#check Trefoil.Hopf.planarCross_chord
#print axioms Trefoil.Hopf.planarCross_chord

#check Trefoil.Hopf.strict_between_convex_values
#print axioms Trefoil.Hopf.strict_between_convex_values

#check Trefoil.Hopf.third_fraction_avoids_zero
#print axioms Trefoil.Hopf.third_fraction_avoids_zero

#check Trefoil.Hopf.choose_transverse_chord_direction
#print axioms Trefoil.Hopf.choose_transverse_chord_direction

#check Trefoil.Hopf.forward_window_of_planar_arcs
#print axioms Trefoil.Hopf.forward_window_of_planar_arcs

#check Trefoil.Hopf.hopf_from_planar_arcs
#print axioms Trefoil.Hopf.hopf_from_planar_arcs

#check Trefoil.Hopf.ContinuousRing.local_arc
#print axioms Trefoil.Hopf.ContinuousRing.local_arc

#check Trefoil.Hopf.planar_common_zeros
#print axioms Trefoil.Hopf.planar_common_zeros

#check Trefoil.Hopf.planar_chords_geometry
#print axioms Trefoil.Hopf.planar_chords_geometry

#check Trefoil.Hopf.positive_gap_neighborhoods
#print axioms Trefoil.Hopf.positive_gap_neighborhoods

#check Trefoil.Hopf.hopf_from_three_planar_neighborhoods
#print axioms Trefoil.Hopf.hopf_from_three_planar_neighborhoods

#check Trefoil.Hopf.hopf_from_horizontal_straddled_crossing
#print axioms Trefoil.Hopf.hopf_from_horizontal_straddled_crossing

#check Trefoil.Hopf.ContinuousRing.mapHomeomorph_carrier
#print axioms Trefoil.Hopf.ContinuousRing.mapHomeomorph_carrier

#check Trefoil.Hopf.inscribed_hopf_affine_image
#print axioms Trefoil.Hopf.inscribed_hopf_affine_image

#check Trefoil.Hopf.hopf_from_straddled_crossing
#print axioms Trefoil.Hopf.hopf_from_straddled_crossing

#check Trefoil.Hopf.continuousRing_straddled_crossing_hopf
#print axioms Trefoil.Hopf.continuousRing_straddled_crossing_hopf

#print Trefoil.Hopf.InscribedHopfTriangles
#print Trefoil.Hopf.Straddles

#check Trefoil.Hopf.triangle_independent_of_section
#print axioms Trefoil.Hopf.triangle_independent_of_section

#check Trefoil.Hopf.vertex_opposite_edge_open_section
#print axioms Trefoil.Hopf.vertex_opposite_edge_open_section

#check Trefoil.Hopf.adjacent_edges_open_section
#print axioms Trefoil.Hopf.adjacent_edges_open_section

#check Trefoil.Hopf.triangle_height_zero_of_span
#print axioms Trefoil.Hopf.triangle_height_zero_of_span

#check Trefoil.Hopf.triangle_span_of_height_zero
#print axioms Trefoil.Hopf.triangle_span_of_height_zero

#check Trefoil.Hopf.inscribed_hopf_of_section
#print axioms Trefoil.Hopf.inscribed_hopf_of_section

#check Trefoil.Hopf.inscribed_hopf_vertex_section
#print axioms Trefoil.Hopf.inscribed_hopf_vertex_section

#check Trefoil.Hopf.ContinuousRing.anchored_finite_support
#print axioms Trefoil.Hopf.ContinuousRing.anchored_finite_support

#check Trefoil.Hopf.affine_nonneg_on_hull
#print axioms Trefoil.Hopf.affine_nonneg_on_hull

#check Trefoil.Hopf.affine_nonpos_on_hull
#print axioms Trefoil.Hopf.affine_nonpos_on_hull

#check Trefoil.Hopf.source_straddles_at_hull_interior
#print axioms Trefoil.Hopf.source_straddles_at_hull_interior

#check Trefoil.Hopf.spatial_source_straddles
#print axioms Trefoil.Hopf.spatial_source_straddles

#check Trefoil.Hopf.triangle_independent_off_line
#print axioms Trefoil.Hopf.triangle_independent_off_line

#check Trefoil.Hopf.spatial_anchors_crossing_hopf
#print axioms Trefoil.Hopf.spatial_anchors_crossing_hopf

#check Trefoil.Hopf.triangle_exit_anchor_edge
#print axioms Trefoil.Hopf.triangle_exit_anchor_edge

#check Trefoil.Hopf.affine_apply_blend
#print axioms Trefoil.Hopf.affine_apply_blend

#check Trefoil.Hopf.affine_zero_on_line
#print axioms Trefoil.Hopf.affine_zero_on_line

#check Trefoil.Hopf.openBase_of_opposite_height
#print axioms Trefoil.Hopf.openBase_of_opposite_height

#check Trefoil.Hopf.spatial_blue_triangle_hopf
#print axioms Trefoil.Hopf.spatial_blue_triangle_hopf

#check Trefoil.Hopf.InscribedHopfTriangles.symm
#print axioms Trefoil.Hopf.InscribedHopfTriangles.symm

#check Trefoil.Hopf.affine_zero_on_span
#print axioms Trefoil.Hopf.affine_zero_on_span

#check Trefoil.Hopf.height_chord_cut
#print axioms Trefoil.Hopf.height_chord_cut

#check Trefoil.Hopf.ContinuousRing.positive_point_off_height_line
#print axioms Trefoil.Hopf.ContinuousRing.positive_point_off_height_line

#check Trefoil.Hopf.ContinuousRing.height_chord_avoids_anchor
#print axioms Trefoil.Hopf.ContinuousRing.height_chord_avoids_anchor

#check Trefoil.Hopf.planar_nonsplit_straddles
#print axioms Trefoil.Hopf.planar_nonsplit_straddles

#check Trefoil.Hopf.triangleHeight_nontrivial
#print axioms Trefoil.Hopf.triangleHeight_nontrivial

#check Trefoil.Hopf.inscribed_hopf_edge_vertex_section
#print axioms Trefoil.Hopf.inscribed_hopf_edge_vertex_section

#check Trefoil.Hopf.continuous_nonsplit_planar_hopf
#print axioms Trefoil.Hopf.continuous_nonsplit_planar_hopf

#check Trefoil.Hopf.inOpenBase_symm
#print axioms Trefoil.Hopf.inOpenBase_symm

#check Trefoil.Hopf.open_chord_avoids_anchor
#print axioms Trefoil.Hopf.open_chord_avoids_anchor

#check Trefoil.Hopf.triangle_boundary_anchor_edge
#print axioms Trefoil.Hopf.triangle_boundary_anchor_edge

#check Trefoil.Hopf.tetrahedron_face_chart
#print axioms Trefoil.Hopf.tetrahedron_face_chart

#check Trefoil.Hopf.tetrahedron_affine_span
#print axioms Trefoil.Hopf.tetrahedron_affine_span

#check Trefoil.Hopf.tetrahedron_face_span
#print axioms Trefoil.Hopf.tetrahedron_face_span

#check Trefoil.Hopf.inscribed_hopf_adjacent_section
#print axioms Trefoil.Hopf.inscribed_hopf_adjacent_section

#check Trefoil.Hopf.positive_base_weight_of_zero_height
#print axioms Trefoil.Hopf.positive_base_weight_of_zero_height

#check Trefoil.Hopf.spatial_face_boundary_hopf
#print axioms Trefoil.Hopf.spatial_face_boundary_hopf

#check Trefoil.Hopf.spatial_face_interior_hopf
#print axioms Trefoil.Hopf.spatial_face_interior_hopf

#check Trefoil.Hopf.spatial_blue_tetrahedron_hopf
#print axioms Trefoil.Hopf.spatial_blue_tetrahedron_hopf

#check Trefoil.Hopf.ContinuousRing.spatial_or_planar
#print axioms Trefoil.Hopf.ContinuousRing.spatial_or_planar

#check Trefoil.Hopf.continuous_hopf_triangles
#print axioms Trefoil.Hopf.continuous_hopf_triangles

#check Trefoil.Hopf.continuous_hopf_six_points
#print axioms Trefoil.Hopf.continuous_hopf_six_points

#check Trefoil.Hopf.continuous_embeddings_hopf
#print axioms Trefoil.Hopf.continuous_embeddings_hopf

#print Trefoil.Hopf.continuous_hopf_triangles

#print Trefoil.Hopf.continuous_hopf_six_points

#print Trefoil.Hopf.continuous_embeddings_hopf

#print Trefoil.Hopf.ContinuousRing

#print Trefoil.Hopf.EmbeddedSphereSeparates

#print Trefoil.Hopf.InscribedHopfTriangles

#print Trefoil.AmbientIsotopic

#print Trefoil.Hopf.standardHopf

#print Trefoil.roundCircle

#print Trefoil.Hopf.blueCircle
