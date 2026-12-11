import TrexagonCompat
import NondevelopableActualBoxes

namespace Trefoil.Nondevelopable
open Set Filter OneHole.Extraction
open scoped Topology
noncomputable section

theorem finite_positive_radius {ι : Type*} [Finite ι] (P : ι → ℝ → Prop)
    (small : ∀ i, ∃ δ : ℝ, 0<δ ∧ ∀ r∈Ioo (0:ℝ) δ, P i r) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ i, P i r := by
  classical
  letI := Fintype.ofFinite ι
  choose eps positive holds using small
  let S : Finset ℝ := insert 1 (Finset.univ.image eps)
  have nonempty : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let δ := S.min' nonempty
  have δpos : 0<δ := by
    change 0<S.min' nonempty
    have mem := S.min'_mem nonempty
    rcases Finset.mem_insert.mp mem with eq|old
    · rw [eq]; exact zero_lt_one
    · obtain ⟨i,_,same⟩ := Finset.mem_image.mp old
      rw [←same]
      exact positive i
  refine ⟨δ,δpos,?_⟩
  intro r hr i
  have le : δ≤eps i := S.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  exact holds i r ⟨hr.1,hr.2.trans_le le⟩

namespace WallData
open private finite_physicalSites from PhysicalEventApproximation
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

noncomputable def privateReturnStart (cuts : ℝ → ℝ → Space) (i j h : ℝ) : Space :=
  if F.x j<F.x i then K.curve a else K.curve (cuts i h 1+h)

noncomputable def privateReturnEnd (cuts : ℝ → ℝ → Space) (i j h : ℝ) : Space :=
  if F.x j<F.x i then K.curve (cuts i h 1-h) else K.curve (cuts i h 0)

theorem private_spectator_small_radii {i j R scale : ℝ} (cuts : ℝ → ℝ → Space)
    (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d) (different : i≠j)
    (Rp : 0<R) (scale_pos : 0<scale)
    (c0 : cuts i 0= !₂[d,i,F.x i]) (dc : HasStrictDerivAt (cuts i) 0 0) :
    ∃ δ > (0:ℝ), ∀ (r : ℝ) (hr : r∈Ioo (0:ℝ) δ),
      ∃ M : SpatialResolutionFamily K j R
        (F.privateReturnStart cuts i j) (F.privateReturnEnd cuts i j)
        (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) hr.1.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*
          F.toRulingFrame.site 1 (M.source v)=F.x j+r*(2*(v:ℝ)-1) := by
  classical
  by_cases before : F.x j<F.x i
  · have Aeq : F.privateReturnStart cuts i j=(fun _ => K.curve a) := by
      funext h; simp [privateReturnStart,before]
    have Beq : F.privateReturnEnd cuts i j=(fun h => K.curve (cuts i h 1-h)) := by
      funext h; simp [privateReturnEnd,before]
    rw [Aeq,Beq]
    exact F.left_private_scaled_spatial_resolution_small_radii hi hj before Rp scale_pos c0 dc
  · have after : F.x i<F.x j := lt_of_le_of_ne (le_of_not_gt before)
      (fun eq => different (F.position_injective hi hj eq))
    have Aeq : F.privateReturnStart cuts i j=(fun h => K.curve (cuts i h 1+h)) := by
      funext h; simp [privateReturnStart,before]
    have Beq : F.privateReturnEnd cuts i j=(fun h => K.curve (cuts i h 0)) := by
      funext h; simp [privateReturnEnd,before]
    rw [Aeq,Beq]
    exact F.right_private_scaled_spatial_resolution_small_radii hi hj after Rp scale_pos c0 dc

theorem all_private_spectators_small_radii {j R scale : ℝ} (cuts : ℝ → ℝ → Space)
    (hj : j∈physicalSites K a d) (Rp : 0<R) (scale_pos : 0<scale)
    (c0 : ∀ i∈physicalSites K a d, cuts i 0= !₂[d,i,F.x i])
    (dc : ∀ i∈physicalSites K a d, HasStrictDerivAt (cuts i) 0 0) :
    ∃ δ > (0:ℝ), ∀ (r : ℝ) (hr : r∈Ioo (0:ℝ) δ),
      ∀ (i : ℝ) (hi : i∈physicalSites K a d), i≠j →
      ∃ M : SpatialResolutionFamily K j R
        (F.privateReturnStart cuts i j) (F.privateReturnEnd cuts i j)
        (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) hr.1.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*
          F.toRulingFrame.site 1 (M.source v)=F.x j+r*(2*(v:ℝ)-1) := by
  classical
  let I := {i : ℝ // i∈physicalSites K a d ∧ i≠j}
  have fin : {i : ℝ | i∈physicalSites K a d ∧ i≠j}.Finite :=
    (finite_physicalSites K a d).subset (fun _ h => h.1)
  letI : Finite I := fin
  let P (i : I) (r : ℝ) := ∃ rp : 0<r,
    ∃ M : SpatialResolutionFamily K j R
      (F.privateReturnStart cuts i.val j) (F.privateReturnEnd cuts i.val j)
      (fun _ => F.color i.val) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) rp.ne'
        (mul_ne_zero scale_pos.ne' (F.nonzero j hj))
        (mul_ne_zero scale_pos.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*
          F.toRulingFrame.site 1 (M.source v)=F.x j+r*(2*(v:ℝ)-1)
  have small (i : I) : ∃ δ : ℝ, 0<δ ∧ ∀ r∈Ioo (0:ℝ) δ, P i r := by
    obtain ⟨δ,pos,all⟩ := F.private_spectator_small_radii cuts i.property.1 hj i.property.2
      Rp scale_pos (c0 i.val i.property.1) (dc i.val i.property.1)
    refine ⟨δ,pos,?_⟩
    intro r hr
    exact ⟨hr.1,all r hr⟩
  obtain ⟨δ,pos,all⟩ := finite_positive_radius P small
  refine ⟨δ,pos,?_⟩
  intro r hr i hi different
  obtain ⟨rp,M,chart,station⟩ := all r hr ⟨i,hi,different⟩
  exact ⟨M,chart,station⟩

noncomputable def ExhaustiveSourceBox {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side) (L U : ℝ) (W : Set Space) : Prop :=
  StrictMono D.model.source ∧ D.model.source 0<j ∧ j<D.model.source 1 ∧
    (∀ v, D.model.source v∈Ioo L U) ∧
    range D.model.source=Icc (D.model.source 0) (D.model.source 1) ∧
    D.model.box '' (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 1) ⊆ W ∧
    (K.curve '' Icc L U) ∩
        (D.model.box '' (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 1)) =
      range (fun v : Time => D.model.box (v.val,D.model.first v))

theorem common_exhaustive_site_box {j L U : ℝ} (cuts : ℝ → ℝ → Space)
    (hj : j∈physicalSites K a d) (short : U<L+1) (jInside : j∈Ioo L U)
    {W : Set Space} (openW : IsOpen W) (center : K.curve j∈W)
    (c0 : ∀ i∈physicalSites K a d, cuts i 0= !₂[d,i,F.x i])
    (dc : ∀ i∈physicalSites K a d, HasStrictDerivAt (cuts i) 0 0) :
    ∃ R : ℝ, 0<R ∧ ∃ D : F.ChartedResolution j R hj
      (fun _ => K.curve a) (fun h => K.curve (d+h))
      (fun h => decide (0<h)) (𝓝[≠] 0),
      F.ExhaustiveSourceBox D L U W ∧
      ∀ (i : ℝ) (hi : i∈physicalSites K a d), i≠j →
        ∃ M : SpatialResolutionFamily K j R
          (F.privateReturnStart cuts i j) (F.privateReturnEnd cuts i j)
          (fun _ => F.color i) (𝓝[>] 0),
          M.box=D.model.box ∧ M.source=D.model.source ∧ M.first=D.model.first := by
  let P (R scale r : ℝ) := ∃ (sp : 0<scale) (rp : 0<r),
    ∀ (i : ℝ) (hi : i∈physicalSites K a d), i≠j →
      ∃ M : SpatialResolutionFamily K j R
        (F.privateReturnStart cuts i j) (F.privateReturnEnd cuts i j)
        (fun _ => F.color i) (𝓝[>] 0),
      M.box=(F.toRulingFrame.comparisonChart
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))
        (F.x j) r (scale*F.speed j) (scale*F.endSpeed) rp.ne'
        (mul_ne_zero sp.ne' (F.nonzero j hj))
        (mul_ne_zero sp.ne' F.endNonzero)).symm ∧
      ∀ v, F.toRulingFrame.site 0 (M.source v)+
        ((1-deriv (F.toRulingFrame.site 0) j)/(F.speed j))*
          F.toRulingFrame.site 1 (M.source v)=F.x j+r*(2*(v:ℝ)-1)
  have extra (R : ℝ) (Rp : 0<R) (scale : ℝ) (sp : 0<scale) :
      ∃ δ : ℝ, 0<δ ∧ ∀ r∈Ioo (0:ℝ) δ, P R scale r := by
    obtain ⟨δ,pos,all⟩ := F.all_private_spectators_small_radii cuts hj Rp sp c0 dc
    exact ⟨δ,pos,fun r hr => ⟨sp,hr.1,all r hr⟩⟩
  obtain ⟨R,Rp,D,other,properties⟩ :=
    F.shortcut_exhaustive_source_box_with P extra hj short jInside openW center
  refine ⟨R,Rp,D,properties,?_⟩
  intro i hi different
  obtain ⟨sp,rp,all⟩ := other
  obtain ⟨M,chart,station⟩ := all i hi different
  have boxes : M.box=D.model.box := chart.trans D.chart.symm
  have sources : M.source=D.model.source := by
    apply source_sections_equal D.longitudinal_mono.injOn
    · intro v
      simpa only [Metric.mem_ball,Real.dist_eq] using! M.source_near v
    · intro v
      simpa only [Metric.mem_ball,Real.dist_eq] using! D.model.source_near v
    · intro v
      exact (station v).trans (D.station v).symm
  have screens : M.first=D.model.first := by
    ext v
    have same : D.model.box (v.val,M.first v)=D.model.box (v.val,D.model.first v) := by
      rw [←boxes,M.source_eq,boxes,D.model.source_eq,sources]
    exact congrArg Prod.snd (D.model.box.injective same)
  exact ⟨M,boxes,sources,screens⟩

end WallData
end
end Trefoil.Nondevelopable
