import TrexagonCompat
import NondevelopableComparisonWall

namespace Trefoil.Nondevelopable.WallData
open Set Filter OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem left_private_scaled_spatial_resolution_small_radii {i j R scale : ℝ} {cuts : ℝ → Space}
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (before : F.x j<F.x i) (Rp : 0<R) (scale_pos : 0<scale)
    (c0 : cuts 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt cuts 0 0) :
    ∃ δ > (0:ℝ), ∀ (r : ℝ) (hr : r∈Ioo (0:ℝ) δ), ∃ M : SpatialResolutionFamily K j R
      (fun _ => K.curve a) (fun h => K.curve (cuts h 1-h))
      (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) hr.1.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 (M.source v)=
          F.x j+r*(2*(v:ℝ)-1) := by
  let G := F.toRulingFrame
  have ic := G.hit_coordinates (F.hit i hi)
  have jc := G.hit_coordinates (F.hit j hj)
  have it := G.tangent_coordinates (F.tangent i hi)
  have jt := G.tangent_coordinates (F.tangent j hj)
  obtain ⟨δ,δp,atR⟩ :=
    left_private_local_resolution_scaled_small_radii (G.site 0) (G.site 1) (G.site 2)
      c0 dc (F.frac i hi).1 ⟨(F.frac j hj).1,before⟩
      (F.nonzero i hi) (F.nonzero j hj) F.endNonzero Rp scale_pos
      (G.site_smooth 0) (G.site_smooth 1) (G.site_smooth 2)
      ic.1 ic.2.1 ic.2.2 jc.1 jc.2.1 jc.2.2 it.1 it.2 jt.1 jt.2
  refine ⟨δ,δp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  obtain ⟨s,near,station,inside,left,right,f,limit,movie⟩ := atR r hr
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let chart := G.comparisonChart m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
    rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero)
  refine ⟨{
    box := chart.symm
    source := s
    fraction := f
    first := sourceGraph (G.site 1) (G.site 2) (G.site_smooth 1).continuous
      (G.site_smooth 2).continuous (scale*F.speed j) (scale*F.endSpeed) (F.x j) s
    second := fun h => chordGraph 0 0 (G.site 1 (cuts h 1-h)) (G.site 2 (cuts h 1-h))
      (scale*F.speed j) (scale*F.endSpeed) (F.x j) (f h)
    source_near := near
    source_eq := G.comparisonChart_source m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
      rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero) s station
    source_inside := inside
    first_left := left
    first_right := right
    second_limit := limit
    fraction_inside := movie.mono (fun h data v => (data.1 v).2)
    second_inside := movie.mono (fun h data => data.2.2.1)
    chord_eq := ?_
    slit := movie.mono (fun h data => data.2.2.2.1)
    crossing := movie.mono (fun h data => data.2.2.2.2) },rfl,station⟩
  filter_upwards [movie] with h data
  intro v
  have eq := G.comparisonChart_chord m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
    rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero) (K.curve a) (K.curve (cuts h 1-h)) (f h)
    (by simpa [RulingFrame.site] using! data.2.1) v
  simpa [RulingFrame.site] using! eq

theorem left_private_scaled_spatial_resolution {i j R scale : ℝ} {cuts : ℝ → Space}
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (before : F.x j<F.x i) (Rp : 0<R) (scale_pos : 0<scale)
    (c0 : cuts 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt cuts 0 0) :
    ∃ (r : ℝ) (rp : 0<r), ∃ M : SpatialResolutionFamily K j R
      (fun _ => K.curve a) (fun h => K.curve (cuts h 1-h))
      (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) rp.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 (M.source v)=
          F.x j+r*(2*(v:ℝ)-1) := by
  obtain ⟨δ,δp,atR⟩ := left_private_scaled_spatial_resolution_small_radii F hi hj before Rp scale_pos c0 dc
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

theorem right_private_scaled_spatial_resolution_small_radii {i j R scale : ℝ} {cuts : ℝ → Space}
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (after : F.x i<F.x j) (Rp : 0<R) (scale_pos : 0<scale)
    (c0 : cuts 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt cuts 0 0) :
    ∃ δ > (0:ℝ), ∀ (r : ℝ) (hr : r∈Ioo (0:ℝ) δ), ∃ M : SpatialResolutionFamily K j R
      (fun h => K.curve (cuts h 1+h)) (fun h => K.curve (cuts h 0))
      (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) hr.1.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 (M.source v)=
          F.x j+r*(2*(v:ℝ)-1) := by
  let G := F.toRulingFrame
  have ic := G.hit_coordinates (F.hit i hi)
  have jc := G.hit_coordinates (F.hit j hj)
  have it := G.tangent_coordinates (F.tangent i hi)
  have jt := G.tangent_coordinates (F.tangent j hj)
  have dc' := G.hit_coordinates (j:=d) (p:=1) (by simp [edge])
  obtain ⟨δ,δp,atR⟩ :=
    right_private_local_resolution_scaled_small_radii (G.site 0) (G.site 1) (G.site 2)
      c0 dc (F.frac i hi).2 ⟨after,(F.frac j hj).2⟩
      (F.nonzero i hi) (F.nonzero j hj) F.endNonzero Rp scale_pos
      (G.site_smooth 0) (G.site_smooth 1) (G.site_smooth 2)
      ic.1 ic.2.1 ic.2.2 dc'.1 dc'.2.1 dc'.2.2 jc.1 jc.2.1 jc.2.2 it.1 it.2 jt.1 jt.2
  refine ⟨δ,δp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  obtain ⟨s,near,station,inside,left,right,f,limit,movie⟩ := atR r hr
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let chart := G.comparisonChart m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
    rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero)
  refine ⟨{
    box := chart.symm
    source := s
    fraction := f
    first := sourceGraph (G.site 1) (G.site 2) (G.site_smooth 1).continuous
      (G.site_smooth 2).continuous (scale*F.speed j) (scale*F.endSpeed) (F.x j) s
    second := fun h => chordGraph (G.site 1 (cuts h 1+h)) (G.site 2 (cuts h 1+h))
      (G.site 1 (cuts h 0)) (G.site 2 (cuts h 0)) (scale*F.speed j) (scale*F.endSpeed) (F.x j) (f h)
    source_near := near
    source_eq := G.comparisonChart_source m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
      rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero) s station
    source_inside := inside
    first_left := left
    first_right := right
    second_limit := limit
    fraction_inside := movie.mono (fun h data v => (data.1 v).2)
    second_inside := movie.mono (fun h data => data.2.2.1)
    chord_eq := ?_
    slit := movie.mono (fun h data => data.2.2.2.1)
    crossing := movie.mono (fun h data => data.2.2.2.2) },rfl,station⟩
  filter_upwards [movie] with h data
  intro v
  exact G.comparisonChart_chord m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
    rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero) (K.curve (cuts h 1+h)) (K.curve (cuts h 0)) (f h)
    data.2.1 v

theorem right_private_scaled_spatial_resolution {i j R scale : ℝ} {cuts : ℝ → Space}
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (after : F.x i<F.x j) (Rp : 0<R) (scale_pos : 0<scale)
    (c0 : cuts 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt cuts 0 0) :
    ∃ (r : ℝ) (rp : 0<r), ∃ M : SpatialResolutionFamily K j R
      (fun h => K.curve (cuts h 1+h)) (fun h => K.curve (cuts h 0))
      (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) rp.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 (M.source v)=
          F.x j+r*(2*(v:ℝ)-1) := by
  obtain ⟨δ,δp,atR⟩ := right_private_scaled_spatial_resolution_small_radii F hi hj after Rp scale_pos c0 dc
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

theorem shortcut_scaled_spatial_resolution_small_radii {j R scale : ℝ}
    (hj : j∈physicalSites K a d) (Rp : 0<R) (scale_pos : 0<scale) :
    ∃ δ > (0:ℝ), ∀ (r : ℝ) (hr : r∈Ioo (0:ℝ) δ), ∃ M : SpatialResolutionFamily K j R
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) hr.1.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 (M.source v)=
          F.x j+r*(2*(v:ℝ)-1) := by
  let G := F.toRulingFrame
  have jc := G.hit_coordinates (F.hit j hj)
  have jt := G.tangent_coordinates (F.tangent j hj)
  have dc' := G.hit_coordinates (j:=d) (p:=1) (by simp [edge])
  have dt := G.tangent_coordinates F.endTangent
  obtain ⟨δ,δp,atR⟩ :=
    shortcut_local_resolution_scaled_small_radii (G.site 0) (G.site 1) (G.site 2)
      (F.frac j hj) (F.nonzero j hj) F.endNonzero Rp scale_pos
      (G.site_smooth 0) (G.site_smooth 1) (G.site_smooth 2)
      jc.1 jc.2.1 jc.2.2 dc'.1 dc'.2.1 dc'.2.2 jt.1 jt.2 dt.1 (by simpa using! dt.2)
  refine ⟨δ,δp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  obtain ⟨s,near,station,inside,left,right,f,limit,movie⟩ := atR r hr
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let chart := G.comparisonChart m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
    rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero)
  refine ⟨{
    box := chart.symm
    source := s
    fraction := f
    first := sourceGraph (G.site 1) (G.site 2) (G.site_smooth 1).continuous
      (G.site_smooth 2).continuous (scale*F.speed j) (scale*F.endSpeed) (F.x j) s
    second := fun h => chordGraph 0 0 (G.site 1 (d+h)) (G.site 2 (d+h))
      (scale*F.speed j) (scale*F.endSpeed) (F.x j) (f h)
    source_near := near
    source_eq := G.comparisonChart_source m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
      rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero) s station
    source_inside := inside
    first_left := left
    first_right := right
    second_limit := limit
    fraction_inside := movie.mono (fun h data v => (data.1 v).2)
    second_inside := movie.mono (fun h data => data.2.2.1)
    chord_eq := ?_
    slit := movie.mono (fun h data => data.2.2.2.1)
    crossing := movie.mono (fun h data => data.2.2.2.2) },rfl,station⟩
  filter_upwards [movie] with h data
  intro v
  have eq := G.comparisonChart_chord m (F.x j) r (scale*F.speed j) (scale*F.endSpeed)
    rp.ne' (mul_ne_zero scale_pos.ne' (F.nonzero j hj)) (mul_ne_zero scale_pos.ne' F.endNonzero) (K.curve a) (K.curve (d+h)) (f h)
    (by simpa [RulingFrame.site] using! data.2.1) v
  simpa [RulingFrame.site] using! eq

theorem shortcut_scaled_spatial_resolution {j R scale : ℝ}
    (hj : j∈physicalSites K a d) (Rp : 0<R) (scale_pos : 0<scale) :
    ∃ (r : ℝ) (rp : 0<r), ∃ M : SpatialResolutionFamily K j R
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) rp.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 (M.source v)=
          F.x j+r*(2*(v:ℝ)-1) := by
  obtain ⟨δ,δp,atR⟩ := shortcut_scaled_spatial_resolution_small_radii F hj Rp scale_pos
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

end
end Trefoil.Nondevelopable.WallData
