import TrexagonCompat
import NondevelopableUniformGeometry
import NondevelopableUniformCollarData
import NondevelopableCollarComparison
import NondevelopableUniformOutside

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes.TwoFaceCollars
open Set Filter Metric GraphMetric CylinderGluing
open scoped Topology NNReal
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable {B : F.SimultaneousBoxes L U O} (C : B.TwoFaceCollars)

noncomputable def mark (_C : B.TwoFaceCollars) (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) (h : ℝ) : ℂ :=
  B.faceScreen j h (if e then 1 else 0)

noncomputable def imagePoint (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h z : ℝ) (x : ℂ) : ℂ :=
  x+(C.cutoff j false z*diskCutoff (C.radius j false) x) • C.mark j false h+
    (C.cutoff j true z*diskCutoff (C.radius j true) x) • C.mark j true h

noncomputable def screenImage (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h : ℝ)
    (p : C(Time,ℂ)) : C(Time,ℂ) :=
  collarImage (C.cutoff j false) (C.cutoff j true) (C.radius j false) (C.radius j true)
    p (C.mark j false h,C.mark j true h)

noncomputable def physicalShift (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) (h : ℝ)
    (X : Space) : Space :=
  F.toRulingFrame.physicalCollarShift (B.shear j) (F.x j.val) (B.data j).radius
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (B.data j).radius_pos.ne'
    (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
    (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero)
    (C.cutoff j e) (C.radius j e) (C.mark j e h) X

noncomputable def shiftConstant (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) (h : ℝ) : ℝ≥0 :=
  F.toRulingFrame.physicalCollarLipschitz (B.shear j) (F.x j.val) (B.data j).radius
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (C.constant j e) (C.radius j e) (C.mark j e h)

noncomputable def shiftBound (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) (h : ℝ) : ℝ :=
  ‖F.toRulingFrame.comparisonFiber (B.shear j) (F.x j.val)
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)‖*‖C.mark j e h‖

theorem physicalShift_lipschitz (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) (h : ℝ) :
    LipschitzWith (C.shiftConstant j e h) (C.physicalShift j e h) :=
  F.toRulingFrame.physicalCollarShift_lipschitz _ _ _ _ _ _ _ _ _
    (C.bounds j e) (C.lipschitz j e) (C.positive j e) _

theorem physicalShift_bound (j : WallData.Site (K:=K) (a:=a) (d:=d)) (e : Bool) (h : ℝ)
    (X : Space) : ‖C.physicalShift j e h X‖≤C.shiftBound j e h :=
  F.toRulingFrame.physicalCollarShift_bound _ _ _ _ _ _ _ _ _ (C.bounds j e) (C.positive j e) _ X

theorem physicalShift_supported (j : WallData.Site (K:=K) (a:=a) (d:=d))
    (e : Bool) (h : ℝ) {X : Space} (outside : X∉C.room j) : C.physicalShift j e h X=0 := by
  apply F.toRulingFrame.physicalCollarShift_eq_zero
  by_cases zero : C.cutoff j e (B.comparisonCoordinates j X).1=0
  · exact Or.inl zero
  · right
    apply le_of_not_gt
    intro small
    have inside := C.supported j e (B.comparisonCoordinates j X).1
      (B.comparisonCoordinates j X).2 zero small
    rw [B.box_coordinates,Homeomorph.symm_apply_apply] at inside
    exact outside inside

theorem physicalShift_box_sum (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h z : ℝ) (x : ℂ) :
    (B.data j).model.box (z,x)+
        (C.physicalShift j false h ((B.data j).model.box (z,x))+
          C.physicalShift j true h ((B.data j).model.box (z,x))) =
      (B.data j).model.box (z,C.imagePoint j h z x) := by
  let G := F.toRulingFrame
  let A := (C.cutoff j false z*diskCutoff (C.radius j false) x) • C.mark j false h
  let D := (C.cutoff j true z*diskCutoff (C.radius j true) x) • C.mark j true h
  have step := G.comparisonChart_fiber_increment (B.shear j) (F.x j.val) (B.data j).radius
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (B.data j).radius_pos.ne'
    (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
    (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero) (z,x) (A+D)
  change (B.comparisonCoordinates j).symm ((z,x)+(0,A+D))-
    (B.comparisonCoordinates j).symm (z,x)=_ at step
  rw [←B.box_coordinates] at step
  have shifts : C.physicalShift j false h ((B.data j).model.box (z,x))+
      C.physicalShift j true h ((B.data j).model.box (z,x))=
      G.comparisonFiber (B.shear j) (F.x j.val)
        ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed) (A+D) := by
    unfold physicalShift RulingFrame.physicalCollarShift
    change G.comparisonFiber _ _ _ _
        ((C.cutoff j false ((B.comparisonCoordinates j) ((B.data j).model.box (z,x))).1*
          diskCutoff (C.radius j false) ((B.comparisonCoordinates j) ((B.data j).model.box (z,x))).2) •
            C.mark j false h)+
      G.comparisonFiber _ _ _ _
        ((C.cutoff j true ((B.comparisonCoordinates j) ((B.data j).model.box (z,x))).1*
          diskCutoff (C.radius j true) ((B.comparisonCoordinates j) ((B.data j).model.box (z,x))).2) •
            C.mark j true h)=_
    rw [B.box_coordinates,Homeomorph.apply_symm_apply,←map_add]
  rw [shifts,←step]
  simp only [Prod.mk_add_mk,add_zero]
  change _=(B.data j).model.box (z,x+A+D)
  rw [add_sub_cancel]
  congr 2
  abel

theorem boundary_motion {c : ℝ≥0} (positive : 0<c) (small : c<1)
    {η : ℝ} (hp : 0<η) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ X, H 0 X=X) ∧
      (∀ t X, dist (H t X) X≤η) ∧
      LipschitzWith c (fun X => H 1 X-X) ∧
      ∀ j (u : Time) x, ‖x‖≤1 →
        H 1 ((B.data j).model.box (u.val,x))=
          (B.data j).model.box (u.val,C.imagePoint j h u.val x) := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  letI : Fintype (WallData.Site (K:=K) (a:=a) (d:=d)) := Fintype.ofFinite _
  have mc (i : WallData.Site (K:=K) (a:=a) (d:=d) × Bool) :
      ContinuousAt (fun h => C.mark i.1 i.2 h) 0 :=
    (continuous_eval.comp ((B.faceScreen_continuous i.1).prodMk continuous_const)).continuousAt
  have mz (i : WallData.Site (K:=K) (a:=a) (d:=d) × Bool) : C.mark i.1 i.2 0=0 := by
    simp [mark,B.faceScreen_zero]
  have near := F.toRulingFrame.eventually_small_physical_collars
    (fun i : WallData.Site (K:=K) (a:=a) (d:=d) × Bool => B.shear i.1)
    (fun i => F.x i.1.val) (fun i => (B.data i.1).radius)
    (fun i => (B.data i.1).scale*F.speed i.1.val)
    (fun i => (B.data i.1).scale*F.endSpeed)
    (fun i => C.constant i.1 i.2) (fun i => C.radius i.1 i.2)
    (fun h i => C.mark i.1 i.2 h) mc mz positive hp
  filter_upwards [near] with h bounds
  have lip_small : (∑ j, (C.shiftConstant j false h+C.shiftConstant j true h))<c := by
    simpa [shiftConstant,Fintype.sum_prod_type,add_comm] using! bounds.1
  have norm_small : (∑ j, (C.shiftBound j false h+C.shiftBound j true h))<η := by
    simpa [shiftBound,Fintype.sum_prod_type,add_comm] using! bounds.2
  let D j X := C.physicalShift j false h X+C.physicalShift j true h X
  obtain ⟨H,forward,backward,start,_,local_formula,_,uniform,lip⟩ :=
    finite_supported_displacement_motion C.room C.disjoint D
      (fun j => C.shiftConstant j false h+C.shiftConstant j true h)
      (fun j => C.shiftBound j false h+C.shiftBound j true h)
      (fun j => (C.physicalShift_lipschitz j false h).add (C.physicalShift_lipschitz j true h))
      (fun j X => (norm_add_le ..).trans
        (add_le_add (C.physicalShift_bound j false h X) (C.physicalShift_bound j true h X)))
      (fun j X outside => by simp [D,C.physicalShift_supported j false h outside,
        C.physicalShift_supported j true h outside]) (lip_small.trans small)
  refine ⟨H,forward,backward,start,fun t X => (uniform t X).trans norm_small.le,
    lip.weaken lip_small.le,?_⟩
  intro j u x inside
  have room : (B.data j).model.box (u.val,x)∈C.room j := by
    apply C.contains j
    exact ⟨(u.val,x),⟨u.property,by simpa using! inside⟩,rfl⟩
  rw [local_formula j 1 _ room]
  simp only [Set.Icc.coe_one,one_smul]
  exact C.physicalShift_box_sum j h u.val x

theorem imagePoint_source_face (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h : ℝ)
    (v : Time) (face : v=0 ∨ v=1) :
    C.imagePoint j h v.val ((B.data j).model.first v)=(B.data j).model.first v := by
  rcases face with rfl|rfl
  · have margin : C.radius j false≤‖(B.data j).model.first 0‖ := C.source_bound j false
    have zero : diskCutoff (C.radius j false) ((B.data j).model.first 0)=0 := by
      rw [diskCutoff,max_eq_right (sub_nonpos.mpr margin),zero_div]
    have other : C.cutoff j true 0=0 := C.at_other j true
    simp [imagePoint,other,zero]
  · have margin : C.radius j true≤‖(B.data j).model.first 1‖ := C.source_bound j true
    have zero : diskCutoff (C.radius j true) ((B.data j).model.first 1)=0 := by
      rw [diskCutoff,max_eq_right (sub_nonpos.mpr margin),zero_div]
    have other : C.cutoff j false 1=0 := C.at_other j false
    simp [imagePoint,other,zero]

theorem imagePoint_return_face (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h : ℝ)
    (v : Time) (face : v=0 ∨ v=1) :
    C.imagePoint j h v.val 0=B.faceScreen j h v := by
  rcases face with rfl|rfl
  · have zero : diskCutoff (C.radius j false) 0=1 := by
      simp [diskCutoff,(C.positive j false).le,(C.positive j false).ne']
    have own : C.cutoff j false 0=1 := C.at_face j false
    have other : C.cutoff j true 0=0 := C.at_other j true
    simp [imagePoint,mark,own,other,zero]
  · have zero : diskCutoff (C.radius j true) 0=1 := by
      simp [diskCutoff,(C.positive j true).le,(C.positive j true).ne']
    have own : C.cutoff j true 1=1 := C.at_face j true
    have other : C.cutoff j false 1=0 := C.at_other j false
    simp [imagePoint,mark,own,other,zero]

theorem local_comparison : ∀ᶠ h in 𝓝[≠] (0:ℝ),
    ∀ j : WallData.Site (K:=K) (a:=a) (d:=d),
      (∀ u, ‖C.screenImage j h
          (elbow ((B.data j).model.first 0) 0 ((B.data j).model.first 1)) u‖<1 ∧
        ‖C.screenImage j h (elbow 0 (turnMark (decide (0<h))) 0) u‖<1) ∧
      Tangle.Relative
        (C.screenImage j h (elbow ((B.data j).model.first 0) 0 ((B.data j).model.first 1)))
        (C.screenImage j h (elbow 0 (turnMark (decide (0<h))) 0))
        (B.data j).model.first (B.faceScreen j h) {0,1} := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  have one (j : WallData.Site (K:=K) (a:=a) (d:=d)) («over» : Bool) :=
    small_collar_to_actual (C.cutoff j false) (C.cutoff j true)
      (C.positive j false) (C.positive j true)
      (C.at_face j false) (C.at_other j false) (C.at_other j true) (C.at_face j true)
      ((B.data j).model.first 0) ((B.data j).model.first 1) «over»
      ((B.data j).model.source_inside 0) ((B.data j).model.source_inside 1)
      (B.data j).model.first_left (B.data j).model.first_right
      (C.source_bound j false) (C.source_bound j true)
  have marks_cont (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
      Continuous (fun h => (C.mark j false h,C.mark j true h)) :=
    (continuous_eval.comp ((B.faceScreen_continuous j).prodMk continuous_const)).prodMk
      (continuous_eval.comp ((B.faceScreen_continuous j).prodMk continuous_const))
  have marks_tendsto (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
      Tendsto (fun h => (C.mark j false h,C.mark j true h)) (𝓝 (0:ℝ)) (𝓝 (0,0)) := by
    have tendsto : Tendsto (fun h => (C.mark j false h,C.mark j true h))
        (𝓝 (0:ℝ)) (𝓝 (C.mark j false 0,C.mark j true 0)) :=
      (marks_cont j).continuousAt.tendsto
    simpa [mark,B.faceScreen_zero] using! tendsto
  have near := Filter.eventually_all.mpr (fun j =>
    Filter.eventually_all.mpr (fun «over» => (marks_tendsto j).eventually (one j «over»)))
  have crossing := Filter.eventually_all.mpr (fun j => (B.data j).model.crossing)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,B.face_model_eventually,crossing]
    with h collars models actual
  intro j
  have movie := (collars j (decide (0<h)))
  refine ⟨movie.1,?_⟩
  apply movie.2 (B.data j).model.first (B.faceScreen j h)
  have original := actual j
  rw [(models j).2] at original
  exact original

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes.TwoFaceCollars
