import TrexagonCompat
import NondevelopableSimultaneousBoxes
import NondevelopableComparisonPersistence
import NondevelopableBoundaryCollarMetric

namespace Trefoil.Nondevelopable
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology NNReal
noncomputable section

theorem finite_compact_disjoint_rooms {ι X : Type*} [Finite ι] [MetricSpace X]
    (S : ι → Set X) (compact : ∀ i, IsCompact (S i))
    (nonempty : ∀ i, (S i).Nonempty) (apart : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, S i⊆W i) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  let W (i : ι) : Set X := ⋂ j : {j : ι // i≠j}, {x | infDist x (S i) < infDist x (S j.val)}
  refine ⟨W,?_,?_,?_⟩
  · intro i
    exact isOpen_iInter_of_finite (fun j =>
      isOpen_lt (continuous_infDist_pt (S i)) (continuous_infDist_pt (S j.val)))
  · intro i x hx
    apply mem_iInter.mpr
    intro j
    change infDist x (S i) < infDist x (S j.val)
    rw [infDist_zero_of_mem hx]
    apply ((compact j.val).isClosed.notMem_iff_infDist_pos (nonempty j.val)).mp
    exact fun h => disjoint_left.mp (apart j.property) hx h
  · intro i j different
    apply disjoint_left.mpr
    intro x hi hj
    have first : infDist x (S i) < infDist x (S j) := mem_iInter.mp hi ⟨j,different⟩
    have second : infDist x (S j) < infDist x (S i) := mem_iInter.mp hj ⟨i,different.symm⟩
    exact lt_asymm first second

theorem supported_face_cutoff (box : (ℝ × ℂ) ≃ₜ Space)
    {W : Set Space} (openW : IsOpen W)
    (contains : box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) ⊆ W)
    (e : Bool) {r : ℝ} (rp : 0<r) (rsmall : r≤1) :
    ∃ χ : C(ℝ,ℝ), ∃ c : ℝ≥0,
      LipschitzWith c χ ∧ (∀ z, χ z∈Icc (0:ℝ) 1) ∧
      χ (if e then 1 else 0)=1 ∧ χ (if e then 0 else 1)=0 ∧
      ∀ z w, χ z≠0 → ‖w‖<r → box (z,w)∈W := by
  classical
  let face : ℝ := if e then 1 else 0
  letI : CompactSpace ↥(closedBall (0:ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) r)
  have cont : Continuous (fun z : ℝ × ↥(closedBall (0:ℂ) r) => box (z.1,z.2.val)) :=
    box.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have base (w : ↥(closedBall (0:ℂ) r)) : box (face,w.val)∈W := by
    apply contains
    refine ⟨(face,w.val),⟨?_,?_⟩,rfl⟩
    · cases e <;> norm_num [face]
    · exact closedBall_subset_closedBall rsmall w.property
  have near := compact_open_condition _ cont openW (z:=face) base
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp near
  let width := min δ (1/3)
  have wp : 0<width := lt_min pos (by norm_num)
  have wle : width≤1 := (min_le_right δ (1/3)).trans (by norm_num)
  let χ : C(ℝ,ℝ) := ⟨fun z => diskCutoff width (((z-face):ℝ):ℂ),by
    unfold diskCutoff
    fun_prop⟩
  let c : ℝ≥0 := ⟨width⁻¹,(inv_pos.mpr wp).le⟩
  have lip : LipschitzWith c χ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have bound := diskCutoff_distance wp (((x-face):ℝ):ℂ) (((y-face):ℝ):ℂ)
    simpa [χ,c,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,
      sub_sub_sub_cancel_right] using! bound
  refine ⟨χ,c,lip,fun z => diskCutoff_bounds wp _,?_,?_,?_⟩
  · change diskCutoff width (((face-face):ℝ):ℂ)=1
    simp [diskCutoff,wp.le,wp.ne']
  · have distance : ‖((((if e then (0:ℝ) else 1)-face):ℝ):ℂ)‖=1 := by
      cases e <;> norm_num [face]
    change diskCutoff width ((((if e then (0:ℝ) else 1)-face):ℝ):ℂ)=0
    rw [diskCutoff,distance,max_eq_right (sub_nonpos.mpr wle),zero_div]
  · intro z w nonzero ws
    have close : |z-face|<width := by
      apply lt_of_not_ge
      intro no
      apply nonzero
      change diskCutoff width (((z-face):ℝ):ℂ)=0
      simp only [diskCutoff,Complex.norm_real,Real.norm_eq_abs,
        max_eq_right (sub_nonpos.mpr no),zero_div]
    apply small (show z∈ball face δ from ?_) ⟨w,?_⟩
    · simpa only [mem_ball,Real.dist_eq] using! close.trans_le (min_le_left ..)
    · simpa only [mem_closedBall,dist_zero_right] using! ws.le

namespace WallData.SimultaneousBoxes
open private finite_physicalSites from PhysicalEventApproximation
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O)

structure TwoFaceCollars where
  room : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space
  open_room : ∀ j, IsOpen (room j)
  contains : ∀ j, F.solidBox (B.data j)⊆room j
  disjoint : Pairwise (fun i j => Disjoint (room i) (room j))
  cutoff : WallData.Site (K:=K) (a:=a) (d:=d) → Bool → C(ℝ,ℝ)
  radius : WallData.Site (K:=K) (a:=a) (d:=d) → Bool → ℝ
  positive : ∀ j e, 0<radius j e
  half_bound : ∀ j e, radius j e≤1/2
  source_bound : ∀ j e, radius j e≤‖(B.data j).model.first (if e then 1 else 0)‖
  constant : WallData.Site (K:=K) (a:=a) (d:=d) → Bool → ℝ≥0
  lipschitz : ∀ j e, LipschitzWith (constant j e) (cutoff j e)
  bounds : ∀ j e z, cutoff j e z∈Icc (0:ℝ) 1
  at_face : ∀ j e, cutoff j e (if e then 1 else 0)=1
  at_other : ∀ j e, cutoff j e (if e then 0 else 1)=0
  supported : ∀ j e z w, cutoff j e z≠0 → ‖w‖<radius j e →
    (B.data j).model.box (z,w)∈room j

theorem two_face_collars : Nonempty B.TwoFaceCollars := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  have compact (j : WallData.Site (K:=K) (a:=a) (d:=d)) : IsCompact (F.solidBox (B.data j)) :=
    (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).image (B.data j).model.box.continuous
  have nonempty (j : WallData.Site (K:=K) (a:=a) (d:=d)) : (F.solidBox (B.data j)).Nonempty :=
    ⟨(B.data j).model.box (0,0),⟨(0,0),by simp,rfl⟩⟩
  obtain ⟨W,openW,contains,apart⟩ := finite_compact_disjoint_rooms
    (fun j => F.solidBox (B.data j)) compact nonempty B.disjoint
  let radius (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) :=
    min (1/2:ℝ) (‖(B.data j).model.first (if e then 1 else 0)‖/2)
  have normpos (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) :
      0<‖(B.data j).model.first (if e then 1 else 0)‖ := by
    apply norm_pos_iff.mpr
    cases e
    · intro eq
      have neg := (B.data j).model.first_left
      have zero : (B.data j).model.first 0=0 := eq
      simp only [zero,Complex.zero_re,lt_self_iff_false] at neg
    · intro eq
      have pos := (B.data j).model.first_right
      have zero : (B.data j).model.first 1=0 := eq
      simp only [zero,Complex.zero_re,lt_self_iff_false] at pos
  have positive (j) (e) : 0<radius j e := lt_min (by norm_num) (half_pos (normpos j e))
  have half (j) (e) : radius j e≤1/2 := min_le_left ..
  have source (j) (e) : radius j e≤‖(B.data j).model.first (if e then 1 else 0)‖ :=
    (min_le_right ..).trans (half_le_self (norm_nonneg _))
  have one (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) :=
    supported_face_cutoff (B.data j).model.box (openW j) (contains j) e
      (positive j e) ((half j e).trans (by norm_num : (1/2:ℝ)≤1))
  choose χ c lip bounds face other supported using one
  exact ⟨{
    room := W, open_room := openW, contains := contains, disjoint := apart,
    cutoff := χ, radius := radius, positive := positive, half_bound := half,
    source_bound := source, constant := c, lipschitz := lip, bounds := bounds,
    at_face := face, at_other := other, supported := supported }⟩

end WallData.SimultaneousBoxes
end
end Trefoil.Nondevelopable
