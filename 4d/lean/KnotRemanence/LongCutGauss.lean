module

public import KnotRemanence.LongCutCurve

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
noncomputable section

/-- The orientation-preserving change of traversal parameter. -/
def longCutParameters {R : ℝ} (hR : 2 < R) : ℝ ≃ Ioo (0:ℝ) 1 :=
  Equiv.ofBijective (fun t => ⟨longCutClock R t,longCutClock_mem hR t⟩)
    ⟨fun _ _ h => (longCutClock_strictMono hR).injective (congrArg Subtype.val h),
      longCutClock_surjective hR⟩

theorem longCutParameters_clock {R : ℝ} (hR : 2 < R) (s : Ioo (0:ℝ) 1) :
    longCutClock R ((longCutParameters hR).symm s) = s.val :=
  congrArg Subtype.val ((longCutParameters hR).apply_symm_apply s)

theorem longCutParameters_preserves_endpoint_order {R : ℝ} (hR : 2 < R)
    (s u : Ioo (0:ℝ) 1) :
    (longCutParameters hR).symm s < (longCutParameters hR).symm u ↔ s.val < u.val := by
  rw [← longCutParameters_clock hR s,← longCutParameters_clock hR u]
  exact (longCutClock_strictMono hR).lt_iff_lt.symm

theorem longCutClock_hasDerivAt_middle {R t : ℝ} (h : t ∈ Ioo (-R) R) :
    HasDerivAt (longCutClock R) (longCutSlope R) t := by
  have hm : HasDerivAt (fun s : ℝ => 1/2+longCutSlope R*s) (longCutSlope R) t := by
    simpa using (((hasDerivAt_id t).const_mul (longCutSlope R)).const_add (1/2))
  exact hm.congr_of_eventuallyEq (mem_of_superset (Ioo_mem_nhds h.1 h.2)
    (fun u hu => longCutClock_middle hu.1.le hu.2.le))

theorem longCutParameters_middle {R : ℝ} (hR : 2 < R) (s : Ioo (0:ℝ) 1)
    (hs : s.val ∈ Ioo R⁻¹ (1-R⁻¹)) :
    (longCutParameters hR).symm s ∈ Ioo (-R) R := by
  have hleft : longCutClock R (-R) = R⁻¹ := by
    rw [longCutClock_left hR le_rfl,inv_neg,neg_neg]
  have hright : longCutClock R R = 1-R⁻¹ := longCutClock_right hR le_rfl
  refine ⟨(longCutClock_strictMono hR).lt_iff_lt.mp ?_,
    (longCutClock_strictMono hR).lt_iff_lt.mp ?_⟩
  · rw [hleft,longCutParameters_clock]
    exact hs.1
  · rw [hright,longCutParameters_clock]
    exact hs.2

variable (A : FlatCutCurve) {C : ℝ}

theorem FlatCutCurve.long_same_projected_pairs
    (hC : ∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2*cutPlaneSquare (A.curve t))
    (s u : Ioo (0:ℝ) 1) :
    pullProjection (A.long C ((longCutParameters A.radius_gt).symm s)) =
      pullProjection (A.long C ((longCutParameters A.radius_gt).symm u)) ↔
    pullProjection (A.curve s) = pullProjection (A.curve u) := by
  simp only [FlatCutCurve.long,longCutParameters_clock]
  exact cutInversion_same_projected_pairs C (hC s s.2) (hC u u.2)

theorem FlatCutCurve.long_same_height_order
    (hC : ∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2*cutPlaneSquare (A.curve t))
    (s u : Ioo (0:ℝ) 1) (he : pullProjection (A.curve s) = pullProjection (A.curve u)) :
    A.long C ((longCutParameters A.radius_gt).symm s) 2 <
      A.long C ((longCutParameters A.radius_gt).symm u) 2 ↔ A.curve s 2 < A.curve u 2 := by
  simp only [FlatCutCurve.long,longCutParameters_clock]
  exact cutInversion_preserves_height_order C (hC s s.2) (hC u u.2) he (A.offCut s s.2)

theorem FlatCutCurve.long_projected_tangent
    (hC : ∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2*cutPlaneSquare (A.curve t))
    (s : Ioo (0:ℝ) 1) (hs : s.val ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹))
    (v : ProjectionPlane)
    (h₀ : HasDerivAt (fun s => A.curve s 0) v.1 s)
    (h₁ : HasDerivAt (fun s => A.curve s 1) v.2 s) :
    HasDerivAt (fun t => pullProjection (A.long C t))
      (longCutSlope A.radius • cutPlaneTangent (pullProjection (A.curve s)) v)
      ((longCutParameters A.radius_gt).symm s) := by
  let t := (longCutParameters A.radius_gt).symm s
  have hc : longCutClock A.radius t = s := longCutParameters_clock A.radius_gt s
  have hne : cutPlaneRadiusSq (pullProjection (A.curve s)) ≠ 0 := (A.offCut s s.2).ne'
  have hd := cutPlanarMap_hasDerivAt (g := pullProjection ∘ A.curve) h₀ h₁ hne
  rw [← hc] at hd
  have ht := longCutClock_hasDerivAt_middle (longCutParameters_middle A.radius_gt s hs)
  have h := hd.scomp t ht
  rw [hc] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (fun z => cutInversion_projects C
    (hC _ (longCutClock_mem A.radius_gt z))))

/-- Gauss crossing signs are unchanged at every crossing in the compact
middle of the marked arc. The derivative of the clock there is positive. -/
theorem FlatCutCurve.long_projected_sign
    (hC : ∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2*cutPlaneSquare (A.curve t))
    (s u : Ioo (0:ℝ) 1)
    (hs : s.val ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹))
    (hu : u.val ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹))
    (he : pullProjection (A.curve s) = pullProjection (A.curve u))
    (v w : ProjectionPlane)
    (hv₀ : HasDerivAt (fun z => A.curve z 0) v.1 s) (hv₁ : HasDerivAt (fun z => A.curve z 1) v.2 s)
    (hw₀ : HasDerivAt (fun z => A.curve z 0) w.1 u) (hw₁ : HasDerivAt (fun z => A.curve z 1) w.2 u) :
    ∃ v' w' : ProjectionPlane,
      HasDerivAt (fun t => pullProjection (A.long C t)) v' ((longCutParameters A.radius_gt).symm s) ∧
      HasDerivAt (fun t => pullProjection (A.long C t)) w' ((longCutParameters A.radius_gt).symm u) ∧
      (0 < pullPlaneDet v' w' ↔ 0 < pullPlaneDet v w) ∧
      (pullPlaneDet v' w' = 0 ↔ pullPlaneDet v w = 0) := by
  have hv := A.long_projected_tangent hC s hs v hv₀ hv₁
  have hw := A.long_projected_tangent hC u hu w hw₀ hw₁
  refine ⟨_,_,hv,hw,?_⟩
  rw [← he]
  let m := longCutSlope A.radius
  let p := pullProjection (A.curve s)
  have hdet : pullPlaneDet (m • cutPlaneTangent p v) (m • cutPlaneTangent p w) =
    m^2 * pullPlaneDet (cutPlaneTangent p v) (cutPlaneTangent p w) := by
    simp [pullPlaneDet]
    ring
  rw [hdet]
  have hm : 0 < m^2 := sq_pos_of_pos (longCutSlope_pos A.radius_gt)
  have hh := cutPlaneTangent_det_sign p v w (A.offCut s s.2).ne'
  exact ⟨(mul_pos_iff_of_pos_left hm).trans hh.1, (mul_eq_zero_iff_left hm.ne').trans hh.2⟩

end
end KnotRemanence
