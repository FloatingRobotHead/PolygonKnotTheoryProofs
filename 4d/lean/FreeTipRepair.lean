import ProtectedEdgeRepair
import SmoothBranchNormalization
namespace KnotRemanence.MarkedPlane
open Set Filter Metric Topology CompactChartMotion
open scoped ContDiff
noncomputable section

/-- Repair the transverse branch at the free tip of an embedded edge. The
entire incoming edge and its continuation germ remain fixed pointwise. The
support may be chosen inside any prescribed neighborhood of the endpoint. -/
theorem repair_free_tip (a b c : ℝ → ProjectionPlane) {w v z : ProjectionPlane} {l : ℝ}
    (da : HasStrictDerivAt a w 0) (db : HasStrictDerivAt b v 0) (dc : HasStrictDerivAt c z 0)
    (sa : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ a x) (sb : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ b x)
    (sc : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ c x)
    (ab : a 0=b 0) (ac : a 0=c 0) (orient : 0<pullPlaneDet w v*pullPlaneDet w z)
    (hl : l ≤ 0) (ca : ContinuousOn a (Icc l 0)) (ia : InjOn a (Icc l 0))
    {U : Set ProjectionPlane} (hu : U∈𝓝 (a 0)) :
    ∃ (H : AmbientIsotopy ProjectionPlane) (S : Set ProjectionPlane), SmoothEnd H ∧
      IsCompact S ∧ S ⊆ U ∧ Supported H S ∧
      (∀ t x, x∈Icc l 0 → H.homeomorph t (a x)=a x) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), ∀ t, H.homeomorph t (a x)=a x) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), H.homeomorph 1 (b x)=c x) := by
  obtain ⟨C,cs,ci,c0,axis,V,Z,dB,dC,pos⟩ := normalize_transverse_branches a b c da db dc sa sb ab ac orient
  let p : Icc l (0:ℝ) := ⟨0,hl,le_rfl⟩
  let γ := fun x : Icc l (0:ℝ) => a x.val
  have paxis : ∀ᶠ x in 𝓝 p, (C (γ x)).2=0 := by
    have lim : Tendsto (fun x : Icc l (0:ℝ) => x.val) (𝓝 p) (𝓝 0) := continuous_subtype_val.continuousAt
    exact (lim.eventually axis).mono (fun x h => congrArg Prod.snd h)
  have loc := localize_compact_edge (P:=fun y => (C y).2=0) γ ca.domRestrict (fun x y eq => Subtype.ext (ia x.property y.property eq)) p paxis
  have localE : ∀ᶠ y in 𝓝 (a 0), y∈range γ → (C y).2=0 := loc
  have invC : C.symm 0=a 0 := C.symm_apply_eq.mpr c0.symm
  have lim : Tendsto C.symm (𝓝 0) (𝓝 (a 0)) := by simpa only [invC] using (C.symm.continuous.continuousAt (x:=0)).tendsto
  have allowed := lim (inter_mem hu localE)
  obtain ⟨r,rpos,cover⟩ := Metric.mem_nhds_iff.mp allowed
  let K := closedBall (0:ProjectionPlane) (r/2)
  have small : K ⊆ ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have inside : ball (0:ProjectionPlane) (r/2) ∈ 𝓝 0 := ball_mem_nhds _ (by linarith)
  have originB : (C ∘ b) 0=0 := (congrArg C ab.symm).trans c0
  have originC : (C ∘ c) 0=0 := (congrArg C ac.symm).trans c0
  obtain ⟨M,ms,corner,fix⟩ := smooth_repair_transverse_axis (C ∘ b) (C ∘ c) dB dC originB originC
    (sb.mono (fun t h => cs.contDiffAt.comp t h)) (sc.mono (fun t h => cs.contDiffAt.comp t h)) pos inside
  let H := M.conjugate C
  let S := C.symm '' K
  have act (t x) : H.homeomorph t x = C.symm (M.homeomorph t (C x)) := rfl
  have fixK (t x) (h : x∉S ∨ (C x).2=0) : H.homeomorph t x=x := by
    have off : C x ∉ ball 0 (r/2) ∨ (C x).2=0 := h.imp_left (fun h' hb => h' ⟨C x,Metric.ball_subset_closedBall hb,C.symm_apply_apply x⟩)
    rw [act,fix t (C x) off,C.symm_apply_apply]
  have ck : IsCompact K := isCompact_closedBall ..
  refine ⟨H,S,⟨ci.comp (ms.1.comp cs),ci.comp (ms.2.comp cs)⟩,ck.image C.symm.continuous,
    ?_,fun t x hx => fixK t x (Or.inl hx),?_,?_,?_⟩
  · rintro x ⟨z,hz,rfl⟩;exact (cover (small hz)).1
  · intro t x hx
    by_cases hit : a x ∈ S
    · obtain ⟨z,hz,eq⟩ := hit
      have tt := (cover (small hz)).2
      apply fixK _ _ (Or.inr ?_)
      exact eq ▸ tt ⟨⟨x,hx⟩,eq.symm⟩
    · exact fixK _ _ (Or.inl hit)
  · filter_upwards [axis] with x h using fun t => fixK _ _ (Or.inr (congrArg Prod.snd h))
  · filter_upwards [corner] with t h
    rw [act,show M.homeomorph 1 (C (b t))=C (c t) from h,C.symm_apply_apply]

#print axioms repair_free_tip
end
end KnotRemanence.MarkedPlane
