import TrexagonCompat
import Trefoil.PhysicalRadialObstruction
import Mathlib.Analysis.Convex.Topology

namespace Trefoil.Tangle
open Set Metric Filter Topology
open scoped Topology
noncomputable section

theorem MarkedCrossingChart.longitudinal_segments {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (slices : ∀ (s z : ℝ) (p q : ℂ) (v : ℝ),
      C.box s (z,(1-v) • p+v • q) = edge (C.box s (z,p)) (C.box s (z,q)) v) :
    ∀ᶠ s in 𝓝 E.b, ∀ z u : Time, let B := C.box s ∘ chordBand (C.height s)
      B (z,u) = edge (B (0,u)) (B (1,u)) z.val := by
  filter_upwards [C.marks] with s marks
  intro z u
  dsimp only
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let A := K.curve E.a
  let T := K.curve s
  let f (x : ℝ) := C.v+C.shift s+C.radius*(1-2*x)
  let g (x : ℝ) := (C.w+C.radius*(1-2*x))/C.scale s
  have atWidth (t : Time) : C.box s (chordBand (C.height s) (t,u)) =
      edge (edge P Q (f t.val)) (edge A T (g t.val)) u.val := by
    have interp : (u.val:ℂ)*crossingStrand (C.height s) t =
        (1-u.val) • (0:ℂ)+u.val • crossingStrand (C.height s) t := by simp [Complex.real_smul]
    unfold chordBand
    rw [interp,slices,(marks t).2.2.1,(marks t).2.2.2]
  change C.box s (chordBand _ (z,u))=edge (C.box s (chordBand _ (0,u))) (C.box s (chordBand _ (1,u))) _
  rw [atWidth,atWidth,atWidth]
  dsimp [edge,f,g]
  module

private theorem spanning_of_unique_material_intersections (D : (ℝ × ℂ) ≃ₜ Space) (k r : ℝ)
    (each : ∀ u : Time, ∃! z : Time, D (chordBand k (z,u))∈sphere 0 r) :
    Nonempty (SpanningBandIntersection D k r) := by
  let B := D ∘ chordBand k
  let Z := B ⁻¹' sphere 0 r
  have cb : Continuous B := D.continuous.comp (show Continuous (chordBand k) by unfold chordBand; fun_prop)
  have cl : IsClosed Z := isClosed_sphere.preimage cb
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp cl.isCompact
  let π (p : Z) : Time := p.val.2
  have onto : Function.Surjective π := fun u => ⟨⟨((each u).choose,u),(each u).choose_spec.1⟩,rfl⟩
  have inj : Function.Injective π := by
    rintro ⟨⟨a,u⟩,ha⟩ ⟨⟨b,v⟩,hb⟩ eq
    obtain rfl : u=v := eq
    exact Subtype.ext (Prod.ext ((each u).unique ha hb) rfl)
  let e := Equiv.ofBijective π ⟨inj,onto⟩
  let F : Z ≃ₜ Time := Continuous.homeoOfEquivCompactToT2
    (f:=e) (continuous_snd.comp continuous_subtype_val)
  let arc : C(Time,Time × Time) := ⟨fun u => (F.symm u).val,continuous_subtype_val.comp F.symm.continuous⟩
  have width (u : Time) : (arc u).2=u := F.apply_symm_apply u
  refine ⟨⟨arc,IsEmbedding.subtypeVal.comp F.symm.isEmbedding,width 0,width 1,?_,?_⟩⟩
  · intro u nz no
    rw [width]
    exact ⟨lt_of_le_of_ne u.property.1 (fun h => nz (Subtype.ext h.symm)),
      lt_of_le_of_ne u.property.2 (fun h => no (Subtype.ext h))⟩
  · ext x
    constructor
    · rintro ⟨on,⟨p,rfl⟩⟩
      let z : Z := ⟨p,on⟩
      exact ⟨F z,congrArg B (congrArg Subtype.val (F.symm_apply_apply z))⟩
    · rintro ⟨u,rfl⟩
      exact ⟨(F.symm u).property,⟨arc u,rfl⟩⟩

theorem MarkedCrossingChart.spanning_arc_of_visible_attachment {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (slices : ∀ (s z : ℝ) (p q : ℂ) (v : ℝ),
      C.box s (z,(1-v) • p+v • q) = edge (C.box s (z,p)) (C.box s (z,q)) v) :
    ∀ᶠ s in 𝓝 E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ),
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      (∀ u z : Time, let B := C.box s ∘ chordBand (C.height s)
        W (B (z,u))∈sphere 0 r → MapsTo W (openSegment ℝ (B (1,u)) (B (z,u))) (ball 0 r)) →
      Nonempty (SpanningBandIntersection ((C.box s).trans W) (C.height s) r) := by
  filter_upwards [C.longitudinal_segments slices,C.smoothingCircles_trace] with s lines tr
  intro W r inside outside visible
  let B := C.box s ∘ chordBand (C.height s)
  have tip (e : Bool) (u : Time) : B (MarkedCrossingChart.face e,u)∈range (C.smoothingCircle s e) := by
    rw [(tr.1 e).2]; exact .inr ⟨u,rfl⟩
  apply spanning_of_unique_material_intersections
  intro u
  let f (z : Time) := ‖W (B (z,u))‖
  have continuous : Continuous f := by dsimp [f,B,chordBand]; fun_prop
  have lo : f 1<r := mem_ball_zero_iff.mp (inside (tip false u))
  have hi : r<f 0 := lt_of_not_ge (fun h => outside (tip true u) (mem_closedBall_zero_iff.mpr h))
  obtain ⟨c,hc⟩ := intermediate_value_univ (1:Time) 0 continuous (show r∈Icc (f 1) (f 0) from ⟨lo.le,hi.le⟩)
  have hit {z : Time} : W (B (z,u))∈sphere 0 r ↔ f z=r := mem_sphere_zero_iff_norm
  have noTwo (a b : Time) (ab : a.val<b.val) (za : f a=r) (zb : f b=r) : False := by
    have b1 : b.val<1 := lt_of_le_of_ne b.property.2 (fun h => lo.ne (by rwa [show b=1 from Subtype.ext h] at zb))
    let d := (1-b.val)/(1-a.val)
    have dpos : 0<d := div_pos (sub_pos.mpr b1) (sub_pos.mpr (ab.trans b1))
    have d1 : d<1 := (div_lt_one (sub_pos.mpr (ab.trans b1))).mpr (by linarith)
    have coord : d*(1-a.val)=1-b.val := div_mul_cancel₀ _ (sub_pos.mpr (ab.trans b1)).ne'
    have between : B (b,u)∈openSegment ℝ (B (1,u)) (B (a,u)) := by
      refine ⟨1-d,d,sub_pos.mpr d1,dpos,sub_add_cancel 1 d,?_⟩
      have line (v : Time) : B (v,u)=edge (B (0,u)) (B (1,u)) v.val := lines v u
      rw [line a,line b,show b.val=(1-d)+d*a.val by linarith only [coord]]
      unfold edge
      module
    exact (mem_ball_zero_iff.mp (visible u a (hit.mpr za) between)).ne zb
  refine ⟨c,hit.mpr hc,?_⟩
  intro b hb
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt (fun lt => noTwo c b lt hc (hit.mp hb)))
    (le_of_not_gt (fun lt => noTwo b c lt (hit.mp hb) hc))

set_option maxHeartbeats 1000000 in

theorem MarkedCrossingChart.spanning_arc_of_convex_separator {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (slices : ∀ (s z : ℝ) (p q : ℂ) (v : ℝ),
      C.box s (z,(1-v) • p+v • q) = edge (C.box s (z,p)) (C.box s (z,q)) v) :
    ∀ᶠ s in 𝓝 E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ), 0<r →
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      Convex ℝ (W ⁻¹' ball 0 r) →
      Nonempty (SpanningBandIntersection ((C.box s).trans W) (C.height s) r) := by
  filter_upwards [C.spanning_arc_of_visible_attachment slices,C.smoothingCircles_trace] with s arc tr
  intro W r rp inside outside convex
  apply arc W r inside outside
  intro u z
  dsimp only
  intro on
  let U := W ⁻¹' ball 0 r
  have opened : IsOpen U := isOpen_ball.preimage W.continuous
  have start : C.box s (chordBand (C.height s) (1,u))∈U := inside (by
    rw [(tr.1 false).2]; exact .inr ⟨u,rfl⟩)
  have finish : C.box s (chordBand (C.height s) (z,u))∈closure U := by
    change _∈closure (W ⁻¹' ball (0:Space) r)
    rw [←W.preimage_closure,closure_ball (0:Space) rp.ne']
    change W (C.box s (chordBand (C.height s) (z,u)))∈closedBall (0:Space) r
    exact mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp on).le
  have startInside : C.box s (chordBand (C.height s) (1,u))∈interior U := by rwa [opened.interior_eq]
  exact (convex.openSegment_interior_closure_subset_interior startInside finish).trans interior_subset

end
end Trefoil.Tangle
