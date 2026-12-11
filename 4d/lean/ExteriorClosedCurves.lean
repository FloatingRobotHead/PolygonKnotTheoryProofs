import ExteriorDiskComparison
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Disk alignment need only be checked on one traversal of the parameter circle.
The same global planar chart can have either orientation. -/
structure DiskPeriod {A : Type*} (L : DescendingOutsideIntervals A) (r : ℝ)
    (chart : ProjectionPlane ≃ₜ ProjectionPlane) (p q : ℝ → ProjectionPlane) : Prop where
  within : ∀ j, 0 ≤ L.left j ∧ L.right j ≤ 1
  core : ∀ t ∈ Icc (0:ℝ) 1, (∀ j, t ∉ Ioo (L.left j) (L.right j)) →
    p t = q t ∧ diskPower r (chart (p t)) ≤ 0
  exterior : ∀ j t, t ∈ Ioo (L.left j) (L.right j) →
    p t = q t ∨ 0 < diskPower r (chart (p t)) ∧ 0 < diskPower r (chart (q t))
  pole : ∀ t ∈ Icc (0:ℝ) 1, 0 < normSquare (chart (p t)) ∧ 0 < normSquare (chart (q t))

private def clamp (t : ℝ) := max 0 (min t 1)
private theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
private theorem clamp_id {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : clamp t = t := by simp [clamp,h.1,h.2]
private theorem interval_mem {A : Type*} {L : DescendingOutsideIntervals A}
    (w : ∀ j, 0 ≤ L.left j ∧ L.right j ≤ 1) {j : A} {t : ℝ}
    (hh : t ∈ Icc (L.left j) (L.right j)) : t ∈ Icc (0:ℝ) 1 :=
  ⟨(w j).1.trans hh.1,hh.2.trans (w j).2⟩

private def spatialChart (e : ProjectionPlane ≃ₜ ProjectionPlane) : PullSpace ≃ₜ PullSpace :=
  (planeHeightCoordinates.trans (e.prodCongr (Homeomorph.refl ℝ))).trans planeHeightCoordinates.symm

private theorem spatialChart_apply (e : ProjectionPlane ≃ₜ ProjectionPlane) (p : ProjectionPlane) (z : ℝ) :
    spatialChart e (pullPoint p.1 p.2 z) = pullPoint (e p).1 (e p).2 z := by
  rcases p with ⟨x,y⟩
  rfl

/-- Comparison of the actual closed spatial lifts on the full oriented circle.
The comparison fixes the source parameter. The only geometric data are one
globally straightened common disk, its agreed core, and its exterior intervals. -/
theorem compare_closed {A : Type*} [Fintype A] {L : DescendingOutsideIntervals A}
    {p q : ℝ → ProjectionPlane} (hp : Continuous p) (hq : Continuous q) (z : ℝ → ℝ) (hz : Continuous z)
    {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane} (disk : DiskPeriod L r chart p q)
    (clock : ∀ t ∈ L.outside, z t = -t) :
    AmbientRelated
      (closedSource 1 0 (fun t => pullPoint (p t).1 (p t).2 (z t)))
      (closedSource 1 0 (fun t => pullPoint (q t).1 (q t).2 (z t))) := by
  let a (t : ℝ) := chart (p (clamp t))
  let b (t : ℝ) := chart (q (clamp t))
  let h (t : ℝ) := z (clamp t)
  have hc : Continuous clamp := by unfold clamp; fun_prop
  have da : DiskAligned L r a b := by
    refine ⟨fun t none => ?_,fun j t ht => ?_,fun t => disk.pole _ (clamp_mem t)⟩
    · have no : ∀ j, clamp t ∉ Ioo (L.left j) (L.right j) := by
        intro j hj
        by_cases lo : t < 0
        · have eq : clamp t = 0 := by simp [clamp,min_eq_left (lo.le.trans zero_le_one),max_eq_left lo.le]
          rw [eq] at hj; exact (not_lt.mpr (disk.within j).1) hj.1
        · by_cases hi : 1 < t
          · have eq : clamp t = 1 := by simp [clamp,min_eq_right hi.le]
            rw [eq] at hj; exact (not_lt.mpr (disk.within j).2) hj.2
          · exact none j (clamp_id ⟨le_of_not_gt lo,le_of_not_gt hi⟩ ▸ hj)
      obtain ⟨eq,ins⟩ := disk.core _ (clamp_mem _) no
      exact ⟨congrArg chart eq,ins⟩
    · have st := clamp_id (interval_mem disk.within (Ioo_subset_Icc_self ht))
      rcases disk.exterior j t ht with eq|ex
      · left; simpa only [a,b,st] using congrArg chart eq
      · right; simpa only [a,b,st] using ex
  have hh : ∀ t ∈ L.outside, h t = -t := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    simpa only [h,clamp_id (interval_mem disk.within hj)] using clock _ ht
  obtain ⟨F,f⟩ := compare_on_compact hr da (chart.continuous.comp (hp.comp hc))
    (chart.continuous.comp (hq.comp hc)) (hz.comp hc) hh (fun j => (disk.within j).1)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  let e := spatialChart chart
  refine ⟨F.conjugate e,fun x => ?_⟩
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have tmem : t ∈ Ico (0:ℝ) 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property
  change e.symm (F.homeomorph 1 (e (pullPoint (p t).1 (p t).2 (z t)))) = pullPoint (q t).1 (q t).2 (z t)
  apply e.injective; rw [e.apply_symm_apply]
  change F.homeomorph 1 (spatialChart chart (pullPoint (p t).1 (p t).2 (z t))) = spatialChart chart (pullPoint (q t).1 (q t).2 (z t))
  rw [spatialChart_apply,spatialChart_apply]
  simpa only [a,b,h,Function.comp_apply,clamp_id (Ico_subset_Icc_self tmem)] using f t (Ico_subset_Icc_self tmem)

#print axioms compare_closed
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
