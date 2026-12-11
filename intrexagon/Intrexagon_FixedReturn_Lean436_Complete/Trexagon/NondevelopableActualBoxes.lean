import TrexagonCompat
import NondevelopableSourceStation
import NondevelopableComparisonWallScaled

set_option maxHeartbeats 800000

namespace Trefoil.Nondevelopable
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

namespace RulingFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

theorem comparisonChart_chord_station (m p r l c : ℝ)
    (rn : r≠0) (ln : l≠0) (cn : c≠0) (A B : Space) (s : ℝ) :
    (F.comparisonChart m p r l c rn ln cn (edge A B s)).1=
      (((F.coord 0 (A-K.curve a)+m*F.coord 1 (A-K.curve a))+
        s*(F.coord 0 (B-A)+m*F.coord 1 (B-A))-p)/r+1)/2 := by
  rw [comparisonChart_apply]
  have line : edge A B s-K.curve a=(A-K.curve a)+s • (B-A) := by
    unfold edge
    module
  simp only [line,map_add,map_smul,smul_eq_mul]
  ring

theorem comparisonChart_chord_station_injective (m p r l c : ℝ)
    (rn : r≠0) (ln : l≠0) (cn : c≠0) (A B : Space)
    (transverse : F.coord 0 (B-A)+m*F.coord 1 (B-A)≠0) :
    Function.Injective (fun s : ℝ =>
      (F.comparisonChart m p r l c rn ln cn (edge A B s)).1) := by
  intro s u eq
  simp only [comparisonChart_chord_station] at eq
  have hdiv :
      ((F.coord 0 (A-K.curve a)+m*F.coord 1 (A-K.curve a))+
        s*(F.coord 0 (B-A)+m*F.coord 1 (B-A))-p)/r =
      ((F.coord 0 (A-K.curve a)+m*F.coord 1 (A-K.curve a))+
        u*(F.coord 0 (B-A)+m*F.coord 1 (B-A))-p)/r := by linarith
  have hmul := (div_left_inj' rn).mp hdiv
  have hs : s*(F.coord 0 (B-A)+m*F.coord 1 (B-A))=
      u*(F.coord 0 (B-A)+m*F.coord 1 (B-A)) := by linarith
  exact mul_right_cancel₀ transverse hs

end RulingFrame

namespace WallData
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

structure ChartedResolution (j R : ℝ) (hj : j∈physicalSites K a d)
    (A B : ℝ → Space) (bit : ℝ → Bool) (side : Filter ℝ) where
  model : SpatialResolutionFamily K j R A B bit side
  radius : ℝ
  scale : ℝ
  radius_pos : 0<radius
  scale_pos : 0<scale
  radius_inside : radius<min (F.x j) (1-F.x j)
  chart : model.box=(F.toRulingFrame.comparisonChart
    ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
    (F.x j) radius (scale*F.speed j) (scale*F.endSpeed) radius_pos.ne'
    (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
    (mul_ne_zero scale_pos.ne' F.endNonzero)).symm
  station : ∀ v, F.toRulingFrame.site 0 (model.source v)+
    ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*
      F.toRulingFrame.site 1 (model.source v)=F.x j+radius*(2*(v:ℝ)-1)
  longitudinal_mono : StrictMonoOn (fun s => F.toRulingFrame.site 0 s+
    ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 s)
      (ball j R)
  longitudinal_positive : ∀ s∈ball j R,
    0<deriv (fun u => F.toRulingFrame.site 0 u+
      ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*F.toRulingFrame.site 1 u) s
  source_inside_wall : ∀ v, model.source v∈Ioo a d

theorem shortcut_exhaustive_source_box_with (P : ℝ → ℝ → ℝ → Prop)
    (extra : ∀ R : ℝ, 0<R → ∀ scale : ℝ, 0<scale →
      ∃ δ : ℝ, 0<δ ∧ ∀ r∈Ioo (0:ℝ) δ, P R scale r) {j L U : ℝ}
    (hj : j∈physicalSites K a d) (short : U<L+1) (jInside : j∈Ioo L U)
    {W : Set Space} (openW : IsOpen W) (center : K.curve j∈W) :
    ∃ R : ℝ, 0<R ∧ ∃ D : F.ChartedResolution j R hj
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0),
      let M := D.model
      P R D.scale D.radius ∧
      StrictMono M.source ∧ M.source 0<j ∧ j<M.source 1 ∧
      (∀ v, M.source v∈Ioo L U) ∧
      range M.source=Icc (M.source 0) (M.source 1) ∧
      M.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) ⊆ W ∧
      (K.curve '' Icc L U) ∩
          (M.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)) =
        range (fun v : Time => M.box (v.val,M.first v)) := by
  let G := F.toRulingFrame
  let m := (1-deriv (G.site 0) j)/(F.speed j)
  let T := fun s => G.site 0 s+m*G.site 1 s
  have jc := G.hit_coordinates (F.hit j hj)
  have jt := G.tangent_coordinates (F.tangent j hj)
  obtain ⟨R₀,R₀p,positiveDerivative,monotone⟩ := source_longitudinal_positive
    (G.site 0) (G.site 1) (G.site_smooth 0) (G.site_smooth 1) jt.1 (F.nonzero j hj)
  let localBound := min R₀ (min (j-L) (U-j))
  let wallBound := min (j-a) (d-j)
  have localPositive : 0<localBound :=
    lt_min R₀p (lt_min (sub_pos.mpr jInside.1) (sub_pos.mpr jInside.2))
  have wallPositive : 0<wallBound := lt_min (sub_pos.mpr hj.1.1) (sub_pos.mpr hj.1.2)
  let R := min localBound wallBound/2
  have Rp : 0<R := half_pos (lt_min localPositive wallPositive)
  have Rlocal : R≤localBound :=
    (half_le_self (le_of_lt (lt_min localPositive wallPositive))).trans (min_le_left ..)
  have Rwall : R≤wallBound :=
    (half_le_self (le_of_lt (lt_min localPositive wallPositive))).trans (min_le_right ..)
  have Rbound : R≤R₀ ∧ R≤j-L ∧ R≤U-j := by
    exact ⟨Rlocal.trans (min_le_left ..),
      (Rlocal.trans (min_le_right ..)).trans (min_le_left ..),
      (Rlocal.trans (min_le_right ..)).trans (min_le_right ..)⟩
  have mono : StrictMonoOn T (ball j R) := monotone.mono (ball_subset_ball Rbound.1)
  have Tj : T j=F.x j := by simp [T,m,jc.1,jc.2.1]
  obtain ⟨O,openO,centerO,remote⟩ :=
    source_isolation_room K short (Ioo_subset_Icc_self jInside) isOpen_ball (mem_ball_self Rp)
  obtain ⟨ρ,ρp,contained⟩ := G.comparisonChart_room m (F.x j) (F.speed j) F.endSpeed
    (F.nonzero j hj) F.endNonzero (openW.inter openO)
    (show edge (K.curve a) (K.curve d) (F.x j)∈W∩O by rw [←F.hit j hj]; exact ⟨center,centerO⟩)
  let scale := 2/ρ
  have scale_pos : 0<scale := div_pos (by norm_num) ρp
  have scale_small : |scale⁻¹|<ρ := by
    have eq : scale⁻¹=ρ/2 := by dsimp [scale]; field_simp
    rw [eq,abs_of_pos (half_pos ρp)]
    exact half_lt_self ρp
  obtain ⟨δ,δp,construct⟩ := F.shortcut_scaled_spatial_resolution_small_radii hj Rp scale_pos
  obtain ⟨extraRadius,extraPositive,extraBound⟩ := extra R Rp scale scale_pos
  let Rmax := min (min (min δ extraRadius) ρ) (min (F.x j) (1-F.x j))
  have Rmax_pos : 0<Rmax := lt_min (lt_min (lt_min δp extraPositive) ρp)
    (lt_min (F.frac j hj).1 (sub_pos.mpr (F.frac j hj).2))
  let r := Rmax/2
  have rp : 0<r := half_pos Rmax_pos
  have rd : r<δ := (((half_lt_self Rmax_pos).trans_le (min_le_left ..)).trans_le
    (min_le_left ..)).trans_le (min_le_left ..)
  have rextra : r<extraRadius := (((half_lt_self Rmax_pos).trans_le (min_le_left ..)).trans_le
    (min_le_left ..)).trans_le (min_le_right ..)
  have rr : r<ρ := ((half_lt_self Rmax_pos).trans_le (min_le_left ..)).trans_le (min_le_right ..)
  have r_inside : r<min (F.x j) (1-F.x j) :=
    (half_lt_self Rmax_pos).trans_le (min_le_right ..)
  obtain ⟨M,box,station⟩ := construct r ⟨rp,rd⟩
  have sourceV (v : Time) : M.source v∈ball j R := by
    simpa only [mem_ball,Real.dist_eq] using! M.source_near v
  have sourceI (v : Time) : M.source v∈Ioo L U := by
    have h := abs_lt.mp (M.source_near v)
    constructor <;> linarith [Rbound.2.1,Rbound.2.2]
  have sourceOrder := source_station_order mono (mem_ball_self Rp) Tj rp
    M.source sourceV station
  have room : M.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) ⊆ W∩O := by
    rw [box]
    exact contained r scale rp.ne' scale_pos.ne' (by simpa [abs_of_pos rp] using! rr) scale_small
  let D : F.ChartedResolution j R hj (fun _ => K.curve a)
      (fun h => K.curve (d+h)) (fun h => decide (0<h)) (𝓝[≠] 0) := {
    model := M
    radius := r
    scale := scale
    radius_pos := rp
    scale_pos := scale_pos
    radius_inside := r_inside
    chart := box
    station := station
    longitudinal_mono := mono
    longitudinal_positive := fun s hs => positiveDerivative s (ball_subset_ball Rbound.1 hs)
    source_inside_wall := fun v => by
      have h := abs_lt.mp (M.source_near v)
      have left := Rwall.trans (min_le_left (j-a) (d-j))
      have right := Rwall.trans (min_le_right (j-a) (d-j))
      constructor <;> linarith }
  refine ⟨R,Rp,D,
    extraBound r ⟨rp,rextra⟩,
    sourceOrder.1,sourceOrder.2.1,sourceOrder.2.2,
    sourceI,monotone_source_range M.source sourceOrder.1,
    room.trans inter_subset_left,?_⟩
  apply graph_exhausts_solid_trace M.box M.source M.first (Icc L U) (ball j R)
    M.source_eq (fun v => ⟨Ioo_subset_Icc_self (sourceI v),sourceV v⟩)
    (fun v => (M.source_inside v).le)
  · intro s hs inside
    exact remote s hs (room inside).2
  · intro s hs u hu eq
    apply mono.injOn hs hu
    have equalCoord : ((T s-F.x j)/r+1)/2=((T u-F.x j)/r+1)/2 := by
      simpa only [box,Homeomorph.symm_symm,RulingFrame.comparisonChart_apply,
        RulingFrame.site,T,m] using eq
    have equalDiv : (T s-F.x j)/r=(T u-F.x j)/r := by linarith
    have equalNum := (div_left_inj' rp.ne').mp equalDiv
    linarith

theorem shortcut_exhaustive_source_box {j L U : ℝ}
    (hj : j∈physicalSites K a d) (short : U<L+1) (jInside : j∈Ioo L U)
    {W : Set Space} (openW : IsOpen W) (center : K.curve j∈W) :
    ∃ R : ℝ, 0<R ∧ ∃ D : F.ChartedResolution j R hj
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0),
      let M := D.model
      StrictMono M.source ∧ M.source 0<j ∧ j<M.source 1 ∧
      (∀ v, M.source v∈Ioo L U) ∧
      range M.source=Icc (M.source 0) (M.source 1) ∧
      M.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) ⊆ W ∧
      (K.curve '' Icc L U) ∩
          (M.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)) =
        range (fun v : Time => M.box (v.val,M.first v)) := by
  obtain ⟨R,Rp,D,_,properties⟩ := F.shortcut_exhaustive_source_box_with
    (fun _ _ _ => True) (fun _ _ _ _ => ⟨1,zero_lt_one,fun _ _ => trivial⟩)
    hj short jInside openW center
  exact ⟨R,Rp,D,properties⟩

end WallData
end
end Trefoil.Nondevelopable
