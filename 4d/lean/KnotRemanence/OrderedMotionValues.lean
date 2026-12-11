module

public import KnotRemanence.OrderedGaussCompression

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

/-- The value of a minimal large witness survives every coordinate step of
the certified motion. At a wall the local Gauss cancellation supplies the
missing equality between nearby regular values. -/
theorem coordinateStep_ordered_value_eq {G : Type*} [AddCommGroup G] {m n d : ℕ}
    (hd : 1 ≤ d) (hn : 4*d < n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (a b : ℝ) (hinj : InjOn γ (Ioo a b))
    (left right : Fin m) (j : Fin n) (anchors : (Fin m × Fin n) → ℝ)
    (hD : ∀ t, staircasePath left right anchors t ∈ orderedParameterChamber n a b)
    (hB : ∀ t, staircasePath left right anchors t ∉ badConfigurations γ n)
    (hC : ∀ k : Fin (n+1), corner left right k.val anchors ∉ coplanarityWalls γ n)
    (v : Set Point3 → G) (hv : TraceIsotopyInvariant v)
    (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (small : SmallerOrderedValuesZero γ a b v n) :
    v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (corner left right j.val anchors i))).trace =
      v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (corner left right (j.val+1) anchors i))).trace := by
  let u := coordinateStep left right j anchors
  let p (t : ℝ) (i : Fin n) := γ (u t i)
  let P := numberedPolygon (show 3 ≤ n by omega) (p 0)
  let value (t : unitInterval) := v (P.withPoints (p t)).trace
  let W := pathWallTimes γ (coordinateStepPath left right j anchors)
  have hstart : corner left right j.val anchors ∉ coplanarityWalls γ n :=
    hC ⟨j.val,by omega⟩
  have hend : corner left right (j.val+1) anchors ∉ coplanarityWalls γ n :=
    hC ⟨j.val+1,by have := j.isLt; omega⟩
  have hW : W.Finite := coordinateStepPath_finite_wall_times γ hγ left right j anchors hstart
  have hw₀ : (0 : unitInterval) ∉ W := by
    unfold W pathWallTimes
    change (coordinateStepPath left right j anchors) 0 ∉ coplanarityWalls γ n
    rw [Path.source]
    exact hstart
  have hw₁ : (1 : unitInterval) ∉ W := by
    unfold W pathWallTimes
    change (coordinateStepPath left right j anchors) 1 ∉ coplanarityWalls γ n
    rw [Path.target]
    exact hend
  have hcont : Continuous γ := continuous_pi (fun i =>
    continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
  have huc : Continuous u := coordinateStep_continuous left right j anchors
  have hp (i : Fin n) : Continuous (fun t => p t i) :=
    hcont.comp ((continuous_apply i).comp huc)
  have huD (t : unitInterval) : u t ∈ orderedParameterChamber n a b := by
    obtain ⟨r,hr⟩ := coordinateStep_mem_staircase left right anchors j t.val t.property
    change staircasePath left right anchors r = u t at hr
    rw [← hr]
    exact hD r
  have hinj' (t : unitInterval) : Function.Injective (p t) := by
    intro i k h
    exact (huD t).1.injective (hinj ((huD t).2 i) ((huD t).2 k) h)
  have hval : value 0 = value 1 := by
    apply wall_free_value_gluing value W hW _ hw₀ hw₁
    intro t
    obtain ⟨z,hz⟩ := coordinateStep_mem_staircase left right anchors j t.val t.property
    have htB : u t ∉ badConfigurations γ n := by
      change staircasePath left right anchors z = u t at hz
      rw [← hz]
      exact hB z
    have hder (q : Fin 4 → Fin n) (hq : Function.Injective q)
        (hzero : configurationVolume γ q (u t) = 0) :
        ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun s => configurationVolume γ q (u s)) c t := by
      exact ⟨_,stepVolume_event_derivative_ne_zero γ left right j anchors hstart q hq t.val htB hzero,
        stepVolume_hasDerivAt γ hγ left right j anchors q t.val⟩
    have hoff := eventual_off_walls_of_transverse_zeros γ u t.val
      (fun q => ((continuous_configurationVolume γ hγ q).comp huc).continuousAt) hder
    have hE := regular_polygon_event P (by omega) γ u t.val hγ huc (hinj' t) htB hder
    dsimp only at hE
    rcases hE with hstable | hEvent
    · let U : Set ℝ := {s | AmbientRelated (P.withPoints (p t)).realization
          (P.withPoints (p s)).realization}
      refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt hstable,?_⟩
      intro s hs w hw _ _
      have hs' := P.motionTraceAmbientRelated (p t) (p s) hs
      have hw' := P.motionTraceAmbientRelated (p t) (p w) hw
      exact (hv _ _ hs').symm.trans (hv _ _ hw')
    · obtain ⟨event⟩ := hEvent
      obtain ⟨U,hU,hh⟩ := event.ordered_jump_of_formula hd hn γ u a b t.val hp
        (hinj' t) htB hoff P rfl v weight formula small
      refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt hU,?_⟩
      intro s hs w hw hsW hwW
      have htW : t ∈ W := by
        have hnotsimple : u t ∈ coplanarityWalls γ n := by
          obtain ⟨x,hL,hR⟩ := event.collision
          let q : Fin 4 → Fin n := ![event.left,P.next event.left,event.right,P.next event.right]
          exact ⟨q,(P.withPoints (p t)).nonadjacent_indices_injective event.nonadjacent,
            (P.withPoints (p t)).collision_zero_volume γ (u t) rfl event.left event.right x hL hR⟩
        exact hnotsimple
      have hsne : s.val ≠ t.val := fun h => hsW (Subtype.ext h ▸ htW)
      have hwne : w.val ≠ t.val := fun h => hwW (Subtype.ext h ▸ htW)
      exact hh s hs w hw hsne hwne (huD s) (huD w)
  have h₀ : u 0 = corner left right j.val anchors := (coordinateStepPath left right j anchors).source
  have h₁ : u 1 = corner left right (j.val+1) anchors := (coordinateStepPath left right j anchors).target
  change v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u 0 i))).trace =
    v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u 1 i))).trace at hval
  rw [h₀,h₁] at hval
  exact hval

theorem SourceMotion.ordered_value_eq {G : Type*} [AddCommGroup G] {n d : ℕ}
    (hd : 1 ≤ d) (hn : 4*d < n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (a b : ℝ) (hinj : InjOn γ (Ioo a b))
    (v : Set Point3 → G) (hv : TraceIsotopyInvariant v)
    (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (small : SmallerOrderedValuesZero γ a b v n)
    {x y : Fin n → ℝ} (M : SourceMotion γ (orderedParameterChamber n a b) x y) :
    v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (x i))).trace =
      v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (y i))).trace := by
  let value (u : Fin n → ℝ) := v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u i))).trace
  change value x = value y
  induction M with
  | wallFree p _ hW =>
    let p₀ (t : unitInterval) (i : Fin n) := γ (p t i)
    let P := numberedPolygon (show 3 ≤ n by omega) (p₀ 0)
    have hc : Continuous γ := continuous_pi (fun i =>
      continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
    have hp (i : Fin n) : Continuous (fun t => p₀ t i) :=
      hc.comp ((continuous_apply i).comp p.continuous)
    have hs (t : unitInterval) : (P.withPoints (p₀ t)).HasSimpleEdges :=
      (P.withPoints (p₀ t)).simple_edges_of_general_position
        (vertexGeneralPosition_of_off_walls γ (p t) (by omega) (hW t))
    obtain ⟨H,hH⟩ := P.simple_motion_extends_ambient p₀ hp hs
    have ht := P.motionTraceAmbientRelated (p₀ 0) (p₀ 1) ⟨H,hH 1⟩
    have he := hv _ _ ht
    change value (p 0) = value (p 1) at he
    simpa using he
  | staircase left right anchors hD hB hC =>
    have he (j : Fin n) : value (corner left right j.val anchors) =
        value (corner left right (j.val+1) anchors) :=
      coordinateStep_ordered_value_eq hd hn γ hγ a b hinj left right j anchors hD hB hC v hv
        weight formula small
    have hc : ∀ k ≤ n, value (corner left right 0 anchors) = value (corner left right k anchors) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (he ⟨k,by omega⟩)
    simpa only [corner_zero,corner_end] using hc n le_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

end
end KnotRemanence
