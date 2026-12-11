import TrexagonCompat
import Trefoil.PreparedPrivateLinks

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle
open scoped Topology
open private station_edge chart_at_fraction cutScreen from Trefoil.PrivateChordSections
open private chord_coord from NondevelopableComparisonSpatial
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

private theorem screen_edge (i : Fin P.index.m) (X Y : Space) (w : ℝ) :
    (D[i].model.box.symm (edge X Y w)).2 =
      (1-w) • (D[i].model.box.symm X).2 + w • (D[i].model.box.symm Y).2 := by
  rw [D[i].chart]
  apply Complex.ext <;> simp only [Homeomorph.symm_symm,RulingFrame.comparisonChart_apply,
    chord_coord,comparisonScreen_re,comparisonScreen_im,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul] <;> ring

private theorem axis_coords (i : Fin P.index.m) {s w : ℝ} (hit : K.curve s=edge (K.curve a) (K.curve t) w) :
    D[i].model.box.symm (K.curve s) = (((w-F.x (P.site i))/D[i].radius+1)/2,0) := by
  obtain ⟨x,y,z⟩ := F.toRulingFrame.hit_coordinates hit
  rw [D[i].chart,Homeomorph.symm_symm,RulingFrame.comparisonChart_apply]
  change (((F.toRulingFrame.site 0 s+_*F.toRulingFrame.site 1 s-_)/_+1)/2,
    comparisonScreen _ _ _ (F.toRulingFrame.site 1 s) (F.toRulingFrame.site 2 s))=_
  simp [x,y,z,comparisonScreen]

structure CapData (i : Fin P.index.m) (z : Marks) where
  left : Time
  right : Time
  order : 0<left ∧ left<right ∧ right<1
  left_tip : D[i].model.source left=z.1.2
  right_tip : D[i].model.source right=z.2.1
  start_before : (D[i].model.box.symm (K.curve z.1.1)).1<0
  end_after : 1<(D[i].model.box.symm (K.curve z.2.2)).1
  retained : z.1.1<D[i].model.source 0 ∧ D[i].model.source 1<z.2.2
  small : ∀ (p : Bool) (v : Time), ‖(D[i].model.box.symm
    (edge (K.curve (if p then z.2.1 else z.1.1)) (K.curve (if p then z.2.2 else z.1.2)) v)).2‖<1

theorem cap_data_near (i : Fin P.index.m) :
    ∀ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), z.1.2<z.2.1 → Nonempty (P.CapData i z) := by
  let D := D[i]
  let Z : Marks := ((a,P.site i),(P.site i,t))
  let V := D.model.box.symm
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have baseA := P.axis_coords i (s:=a) (w:=0) (by simp [edge])
  have baseB := P.axis_coords i (s:=t) (w:=1) (by simp [edge])
  have baseI := P.axis_coords i ((F.hit _ (P.index.returned i).property))
  have outA : (V (K.curve a)).1<0 := by
    change (D[i].model.box.symm (K.curve a)).1<0
    rw [baseA]
    have lt := D.radius_inside.trans_le (min_le_left ..)
    change ((0-F.x (P.site i))/D.radius+1)/2<0
    have mid : (0-F.x (P.site i))/D.radius < -1 :=
      (div_lt_iff₀ D.radius_pos).mpr (by linarith)
    linarith
  have outB : 1<(V (K.curve t)).1 := by
    change 1<(D[i].model.box.symm (K.curve t)).1
    rw [baseB]
    have lt := D.radius_inside.trans_le (min_le_right ..)
    change 1<((1-F.x (P.site i))/D.radius+1)/2
    have mid : 1<(1-F.x (P.site i))/D.radius :=
      (lt_div_iff₀ D.radius_pos).mpr (by linarith)
    linarith
  have screen (b : Bool) : ∀ᶠ z : Marks in 𝓝 Z, ∀ v : Time,
      ‖(V (edge (K.curve (if b then z.2.1 else z.1.1)) (K.curve (if b then z.2.2 else z.1.2)) v)).2‖<1 := by
    let f (v : Marks × Time) := (V (edge (K.curve (if b then v.1.2.1 else v.1.1.1))
      (K.curve (if b then v.1.2.2 else v.1.1.2)) v.2)).2
    have cont : Continuous f := by cases b <;> dsimp [f,edge] <;> fun_prop
    apply (compact_open_condition f cont isOpen_ball (z:=Z) ?_).mono
      (fun w h v => mem_ball_zero_iff.mp (h v))
    intro v
    cases b <;> dsimp [f,Z,V,D] <;> rw [screen_edge] <;>
      simp only [baseA,baseI,baseB,smul_zero,add_zero,mem_ball_zero_iff,norm_zero,zero_lt_one]
  have station : Continuous (fun r : ℝ => (V (K.curve r)).1) := (V.continuous.comp kc).fst
  have l0 := ((station.comp continuous_fst.fst).tendsto Z).eventually_lt_const outA
  have r1 := ((station.comp continuous_snd.snd).tendsto Z).eventually_const_lt outB
  have lTip := ((continuous_fst.snd : Continuous (fun z : Marks => z.1.2)).tendsto Z).eventually_const_lt
    (P.boxes.exhaustive (P.index.returned i)).2.1
  have rTip := ((continuous_snd.fst : Continuous (fun z : Marks => z.2.1)).tendsto Z).eventually_lt_const
    (P.boxes.exhaustive (P.index.returned i)).2.2.1
  have lRet := ((continuous_fst.fst : Continuous (fun z : Marks => z.1.1)).tendsto Z).eventually_lt_const
    (P.boxes.source_interval_bounds (P.index.returned i)).1
  have rRet := ((continuous_snd.snd : Continuous (fun z : Marks => z.2.2)).tendsto Z).eventually_const_lt
    (P.boxes.source_interval_bounds (P.index.returned i)).2.2
  filter_upwards [l0,r1,lTip,rTip,lRet,rRet,eventually_all.mpr screen] with z a0 b1 low high a' b' size
  intro lr
  have ranges := (P.boxes.exhaustive (P.index.returned i)).2.2.2.2.1
  obtain ⟨u,hu⟩ : z.1.2∈range D.model.source := ranges.symm ▸ ⟨low.le,(lr.trans high).le⟩
  obtain ⟨v,hv⟩ : z.2.1∈range D.model.source := ranges.symm ▸ ⟨(low.trans lr).le,high.le⟩
  have mono := (P.boxes.exhaustive (P.index.returned i)).1
  exact ⟨⟨u,v,⟨mono.lt_iff_lt.mp (hu.symm ▸ low),mono.lt_iff_lt.mp (hu.symm ▸ hv.symm ▸ lr),
    mono.lt_iff_lt.mp (hv.symm ▸ high)⟩,hu,hv,a0,b1,⟨a',b'⟩,size⟩⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
