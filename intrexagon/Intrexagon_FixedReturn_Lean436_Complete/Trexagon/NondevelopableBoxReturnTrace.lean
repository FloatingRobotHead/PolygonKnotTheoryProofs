import TrexagonCompat
import NondevelopableActualBoxes

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} {F : WallData K a d}

open private coord_axes from RulingWallFrame

noncomputable def ChartedResolution.baseFraction {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side) : C(Time,ℝ) :=
  ⟨fun v => F.x j+D.radius*(2*(v:ℝ)-1),by fun_prop⟩

theorem ChartedResolution.baseFraction_inside {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side) (v : Time) :
    D.baseFraction v∈Ioo (0:ℝ) 1 := by
  have left := D.radius_inside.trans_le (min_le_left ..)
  have right := D.radius_inside.trans_le (min_le_right ..)
  change 0<F.x j+D.radius*(2*(v:ℝ)-1) ∧ F.x j+D.radius*(2*(v:ℝ)-1)<1
  constructor <;> nlinarith [v.property.1,v.property.2,D.radius_pos]

theorem ChartedResolution.base_return_eq {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side) (v : Time) :
    D.model.box (v.val,0)=edge (K.curve a) (K.curve d) (D.baseFraction v) := by
  let G := F.toRulingFrame
  have x0 : G.coord 0 (K.curve d-K.curve a)=1 := by simpa using! coord_axes G 0 0
  have y0 : G.coord 1 (K.curve d-K.curve a)=0 := by simpa using! coord_axes G 1 0
  have z0 : G.coord 2 (K.curve d-K.curve a)=0 := by simpa using! coord_axes G 2 0
  rw [D.chart]
  have eq := G.comparisonChart_chord
    ((1-deriv (G.site 0) j)/(F.speed j)) (F.x j)
    D.radius (D.scale*F.speed j) (D.scale*F.endSpeed) D.radius_pos.ne'
    (mul_ne_zero D.scale_pos.ne' (F.nonzero j hj))
    (mul_ne_zero D.scale_pos.ne' F.endNonzero) (K.curve a) (K.curve d) D.baseFraction
    (by intro u; simp [x0,y0,ChartedResolution.baseFraction]) v
  simpa [chordGraph,y0,z0,comparisonScreen] using! eq

theorem ChartedResolution.base_return_trace {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side) :
    (edge (K.curve a) (K.curve d) '' Icc (0:ℝ) 1) ∩
        (D.model.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)) =
      range (fun v : Time => D.model.box (v.val,0)) := by
  apply graph_exhausts_solid_trace D.model.box D.baseFraction
    (ContinuousMap.const Time (0:ℂ)) (Icc (0:ℝ) 1) univ D.base_return_eq
    (fun v => ⟨Ioo_subset_Icc_self (D.baseFraction_inside v),mem_univ _⟩)
    (by intro v; norm_num) (fun _ _ _ => mem_univ _)
  let G := F.toRulingFrame
  have x0 : G.coord 0 (K.curve d-K.curve a)=1 := by simpa using! coord_axes G 0 0
  have y0 : G.coord 1 (K.curve d-K.curve a)=0 := by simpa using! coord_axes G 1 0
  have inj := G.comparisonChart_chord_station_injective
    ((1-deriv (G.site 0) j)/(F.speed j)) (F.x j)
    D.radius (D.scale*F.speed j) (D.scale*F.endSpeed) D.radius_pos.ne'
    (mul_ne_zero D.scale_pos.ne' (F.nonzero j hj))
    (mul_ne_zero D.scale_pos.ne' F.endNonzero) (K.curve a) (K.curve d)
    (by simp [x0,y0])
  simpa only [D.chart,Homeomorph.symm_symm] using! inj.injOn (s:=univ)

theorem ChartedResolution.chord_trace {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side)
    (transverse : ∀ᶠ h in side,
      F.toRulingFrame.coord 0 (B h-A h)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*
          F.toRulingFrame.coord 1 (B h-A h)≠0) :
    ∀ᶠ h in side,
      (edge (A h) (B h) '' Icc (0:ℝ) 1) ∩
          (D.model.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)) =
        range (fun v : Time => D.model.box (v.val,D.model.second h v)) := by
  filter_upwards [D.model.chord_eq,D.model.fraction_inside,D.model.second_inside,transverse]
    with h marks fraction small tran
  apply graph_exhausts_solid_trace D.model.box (D.model.fraction h)
    (D.model.second h) (Icc (0:ℝ) 1) univ marks
    (fun v => ⟨Ioo_subset_Icc_self (fraction v),mem_univ _⟩)
    (fun v => (small v).le) (fun _ _ _ => mem_univ _)
  have inj := F.toRulingFrame.comparisonChart_chord_station_injective
    ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j)) (F.x j)
    D.radius (D.scale*F.speed j) (D.scale*F.endSpeed) D.radius_pos.ne'
    (mul_ne_zero D.scale_pos.ne' (F.nonzero j hj))
    (mul_ne_zero D.scale_pos.ne' F.endNonzero) (A h) (B h) tran
  simpa only [D.chart,Homeomorph.symm_symm] using! inj.injOn (s:=univ)

theorem ChartedResolution.shortcut_chord_trace {j R : ℝ} {hj : j∈physicalSites K a d}
    (D : F.ChartedResolution j R hj
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0)) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ),
      (edge (K.curve a) (K.curve (d+h)) '' Icc (0:ℝ) 1) ∩
          (D.model.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)) =
        range (fun v : Time => D.model.box (v.val,D.model.second h v)) := by
  apply D.chord_trace
  let G := F.toRulingFrame
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let den (h : ℝ) := G.site 0 (d+h)+m*G.site 1 (d+h)
  have dc := G.hit_coordinates (j:=d) (p:=1) (by simp [edge])
  have zero : den 0=1 := by simp [den,dc.1,dc.2.1]
  have continuous_den : Continuous den :=
    ((G.site_smooth 0).continuous.comp (continuous_const.add continuous_id)).add
      (continuous_const.mul ((G.site_smooth 1).continuous.comp (continuous_const.add continuous_id)))
  have near : ∀ᶠ h in 𝓝 (0:ℝ), den h≠0 :=
    continuous_den.continuousAt.eventually (isOpen_ne.mem_nhds (by rw [zero]; norm_num))
  simpa only [den,G,m,RulingFrame.site] using! near.filter_mono nhdsWithin_le_nhds

end
end Trefoil.Nondevelopable.WallData
