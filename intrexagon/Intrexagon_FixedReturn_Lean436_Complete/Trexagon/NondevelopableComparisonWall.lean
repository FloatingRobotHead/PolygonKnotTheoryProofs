import TrexagonCompat
import NondevelopableComparisonSpatial
import NondevelopableComparisonShortcut
import NondevelopableSites

namespace Trefoil.Nondevelopable
open Set Filter OneHole.Extraction
open scoped Topology
noncomputable section

structure SpatialResolutionFamily (K : AnalyticKnot) (j R : ℝ)
    (A B : ℝ → Space) (bit : ℝ → Bool) (side : Filter ℝ) where
  box : (ℝ × ℂ) ≃ₜ Space
  source : C(Time,ℝ)
  fraction : ℝ → C(Time,ℝ)
  first : C(Time,ℂ)
  second : ℝ → C(Time,ℂ)
  source_near : ∀ v, |source v-j|<R
  source_eq : ∀ v, box (v.val,first v)=K.curve (source v)
  source_inside : ∀ v, ‖first v‖<1
  first_left : (first 0).re<0
  first_right : 0<(first 1).re
  second_limit : ∀ v, Tendsto (fun h => second h v) (𝓝 0) (𝓝 0)
  fraction_inside : ∀ᶠ h in side, ∀ v, fraction h v∈Ioo 0 1
  second_inside : ∀ᶠ h in side, ∀ v, ‖second h v‖<1
  chord_eq : ∀ᶠ h in side, ∀ v, box (v.val,second h v)=edge (A h) (B h) (fraction h v)
  slit : ∀ᶠ h in side, ∀ v, sideRotation (bit h)*(second h v-first v)∈Complex.slitPlane
  crossing : ∀ᶠ h in side, Tangle.Relative first (second h)
    (elbow (first 0) 0 (first 1))
    (elbow (second h 0) (turnMark (bit h)) (second h 1)) {0,1}

namespace RulingFrame
open private at_hit hit_deriv from RulingWallFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

theorem hit_coordinates {j p : ℝ} (hit : K.curve j=edge (K.curve a) (K.curve d) p) :
    F.site 0 j=p ∧ F.site 1 j=0 ∧ F.site 2 j=0 := by
  have h := at_hit F (s:=j) (p:=p) (by rw [hit]; unfold edge; module)
  exact ⟨by simpa using! h 0,by simpa using! h 1,by simpa using! h 2⟩

theorem tangent_coordinates {j p l : ℝ}
    (tan : TangentAt K (K.curve d-K.curve a) F.U F.W j p l) :
    deriv (F.site 1) j=l ∧ deriv (F.site 2) j=p*l := by
  obtain ⟨v,tan⟩ := tan
  have h := hit_deriv F tan
  exact ⟨by simpa using! h 1,by simpa [mul_comm] using! h 2⟩

end RulingFrame

namespace WallData
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem left_private_spatial_resolution {i j R : ℝ} {cuts : ℝ → Space}
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (before : F.x j<F.x i) (Rp : 0<R)
    (c0 : cuts 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt cuts 0 0) :
    Nonempty (SpatialResolutionFamily K j R
      (fun _ => K.curve a) (fun h => K.curve (cuts h 1-h))
      (fun _ => F.color i) (𝓝[>] 0)) := by
  let G := F.toRulingFrame
  have ic := G.hit_coordinates (F.hit i hi)
  have jc := G.hit_coordinates (F.hit j hj)
  have it := G.tangent_coordinates (F.tangent i hi)
  have jt := G.tangent_coordinates (F.tangent j hj)
  obtain ⟨r,rp,s,near,station,inside,left,right,f,limit,movie⟩ :=
    left_private_local_resolution_family (G.site 0) (G.site 1) (G.site 2)
      c0 dc (F.frac i hi).1 ⟨(F.frac j hj).1,before⟩
      (F.nonzero i hi) (F.nonzero j hj) F.endNonzero Rp
      (G.site_smooth 0) (G.site_smooth 1) (G.site_smooth 2)
      ic.1 ic.2.1 ic.2.2 jc.1 jc.2.1 jc.2.2 it.1 it.2 jt.1 jt.2
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let chart := G.comparisonChart m (F.x j) r (F.speed j) F.endSpeed
    rp.ne' (F.nonzero j hj) F.endNonzero
  refine ⟨{
    box := chart.symm
    source := s
    fraction := f
    first := sourceGraph (G.site 1) (G.site 2) (G.site_smooth 1).continuous
      (G.site_smooth 2).continuous (F.speed j) F.endSpeed (F.x j) s
    second := fun h => chordGraph 0 0 (G.site 1 (cuts h 1-h)) (G.site 2 (cuts h 1-h))
      (F.speed j) F.endSpeed (F.x j) (f h)
    source_near := near
    source_eq := G.comparisonChart_source m (F.x j) r (F.speed j) F.endSpeed
      rp.ne' (F.nonzero j hj) F.endNonzero s station
    source_inside := inside
    first_left := left
    first_right := right
    second_limit := limit
    fraction_inside := movie.mono (fun h data v => (data.1 v).2)
    second_inside := movie.mono (fun h data => data.2.2.1)
    chord_eq := ?_
    slit := movie.mono (fun h data => data.2.2.2.1)
    crossing := movie.mono (fun h data => data.2.2.2.2) }⟩
  filter_upwards [movie] with h data
  intro v
  have eq := G.comparisonChart_chord m (F.x j) r (F.speed j) F.endSpeed
    rp.ne' (F.nonzero j hj) F.endNonzero (K.curve a) (K.curve (cuts h 1-h)) (f h)
    (by simpa [RulingFrame.site] using! data.2.1) v
  simpa [RulingFrame.site] using! eq

theorem right_private_spatial_resolution {i j R : ℝ} {cuts : ℝ → Space}
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (after : F.x i<F.x j) (Rp : 0<R)
    (c0 : cuts 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt cuts 0 0) :
    Nonempty (SpatialResolutionFamily K j R
      (fun h => K.curve (cuts h 1+h)) (fun h => K.curve (cuts h 0))
      (fun _ => F.color i) (𝓝[>] 0)) := by
  let G := F.toRulingFrame
  have ic := G.hit_coordinates (F.hit i hi)
  have jc := G.hit_coordinates (F.hit j hj)
  have it := G.tangent_coordinates (F.tangent i hi)
  have jt := G.tangent_coordinates (F.tangent j hj)
  have dc' := G.hit_coordinates (j:=d) (p:=1) (by simp [edge])
  obtain ⟨r,rp,s,near,station,inside,left,right,f,limit,movie⟩ :=
    right_private_local_resolution_family (G.site 0) (G.site 1) (G.site 2)
      c0 dc (F.frac i hi).2 ⟨after,(F.frac j hj).2⟩
      (F.nonzero i hi) (F.nonzero j hj) F.endNonzero Rp
      (G.site_smooth 0) (G.site_smooth 1) (G.site_smooth 2)
      ic.1 ic.2.1 ic.2.2 dc'.1 dc'.2.1 dc'.2.2 jc.1 jc.2.1 jc.2.2 it.1 it.2 jt.1 jt.2
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let chart := G.comparisonChart m (F.x j) r (F.speed j) F.endSpeed
    rp.ne' (F.nonzero j hj) F.endNonzero
  refine ⟨{
    box := chart.symm
    source := s
    fraction := f
    first := sourceGraph (G.site 1) (G.site 2) (G.site_smooth 1).continuous
      (G.site_smooth 2).continuous (F.speed j) F.endSpeed (F.x j) s
    second := fun h => chordGraph (G.site 1 (cuts h 1+h)) (G.site 2 (cuts h 1+h))
      (G.site 1 (cuts h 0)) (G.site 2 (cuts h 0)) (F.speed j) F.endSpeed (F.x j) (f h)
    source_near := near
    source_eq := G.comparisonChart_source m (F.x j) r (F.speed j) F.endSpeed
      rp.ne' (F.nonzero j hj) F.endNonzero s station
    source_inside := inside
    first_left := left
    first_right := right
    second_limit := limit
    fraction_inside := movie.mono (fun h data v => (data.1 v).2)
    second_inside := movie.mono (fun h data => data.2.2.1)
    chord_eq := ?_
    slit := movie.mono (fun h data => data.2.2.2.1)
    crossing := movie.mono (fun h data => data.2.2.2.2) }⟩
  filter_upwards [movie] with h data
  intro v
  exact G.comparisonChart_chord m (F.x j) r (F.speed j) F.endSpeed
    rp.ne' (F.nonzero j hj) F.endNonzero (K.curve (cuts h 1+h)) (K.curve (cuts h 0)) (f h)
    data.2.1 v

include F in

theorem shortcut_spatial_resolution {j R : ℝ} (hj : j∈physicalSites K a d) (Rp : 0<R) :
    Nonempty (SpatialResolutionFamily K j R
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0)) := by
  let G := F.toRulingFrame
  have jc := G.hit_coordinates (F.hit j hj)
  have jt := G.tangent_coordinates (F.tangent j hj)
  have dc' := G.hit_coordinates (j:=d) (p:=1) (by simp [edge])
  have dt := G.tangent_coordinates F.endTangent
  obtain ⟨r,rp,s,near,station,inside,left,right,f,limit,movie⟩ :=
    shortcut_local_resolution_family (G.site 0) (G.site 1) (G.site 2)
      (F.frac j hj) (F.nonzero j hj) F.endNonzero Rp
      (G.site_smooth 0) (G.site_smooth 1) (G.site_smooth 2)
      jc.1 jc.2.1 jc.2.2 dc'.1 dc'.2.1 dc'.2.2 jt.1 jt.2 dt.1 (by simpa using! dt.2)
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let chart := G.comparisonChart m (F.x j) r (F.speed j) F.endSpeed
    rp.ne' (F.nonzero j hj) F.endNonzero
  refine ⟨{
    box := chart.symm
    source := s
    fraction := f
    first := sourceGraph (G.site 1) (G.site 2) (G.site_smooth 1).continuous
      (G.site_smooth 2).continuous (F.speed j) F.endSpeed (F.x j) s
    second := fun h => chordGraph 0 0 (G.site 1 (d+h)) (G.site 2 (d+h))
      (F.speed j) F.endSpeed (F.x j) (f h)
    source_near := near
    source_eq := G.comparisonChart_source m (F.x j) r (F.speed j) F.endSpeed
      rp.ne' (F.nonzero j hj) F.endNonzero s station
    source_inside := inside
    first_left := left
    first_right := right
    second_limit := limit
    fraction_inside := movie.mono (fun h data v => (data.1 v).2)
    second_inside := movie.mono (fun h data => data.2.2.1)
    chord_eq := ?_
    slit := movie.mono (fun h data => data.2.2.2.1)
    crossing := movie.mono (fun h data => data.2.2.2.2) }⟩
  filter_upwards [movie] with h data
  intro v
  have eq := G.comparisonChart_chord m (F.x j) r (F.speed j) F.endSpeed
    rp.ne' (F.nonzero j hj) F.endNonzero (K.curve a) (K.curve (d+h)) (f h)
    (by simpa [RulingFrame.site] using! data.2.1) v
  simpa [RulingFrame.site] using! eq

end WallData
end
end Trefoil.Nondevelopable
