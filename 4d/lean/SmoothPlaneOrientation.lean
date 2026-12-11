import SmoothSmallDisplacement
import CompactChartMotion
namespace KnotRemanence.MarkedPlane
open Set Filter Topology CompactChartMotion
open scoped ContDiff
noncomputable section

theorem frame_determinant (L : ProjectionPlane →L[ℝ] ProjectionPlane) (v w : ProjectionPlane) :
    pullPlaneDet (L v) (L w) = pullPlaneDet (L (1,0)) (L (0,1))*pullPlaneDet v w := by
  have coords (p : ProjectionPlane) : L p = p.1 • L (1,0)+p.2 • L (0,1) := by
    rw [←map_smul,←map_smul,←map_add]
    congr 1
    ext <;> simp
  rw [coords v,coords w]
  unfold pullPlaneDet
  change ((v.1*(L (1,0)).1+v.2*(L (0,1)).1)*(w.1*(L (1,0)).2+w.2*(L (0,1)).2) - (v.1*(L (1,0)).2+v.2*(L (0,1)).2)*(w.1*(L (1,0)).1+w.2*(L (0,1)).1)) = _
  ring

/-- A smooth plane diffeomorphism that is the identity near one point has
positive derivative determinant everywhere. In particular it preserves all
oriented transverse crossings, including those outside its fixed region. -/
theorem smooth_orientation_of_fixed_germ (F : ProjectionPlane ≃ₜ ProjectionPlane)
    (s : ContDiff ℝ ∞ F) (j : ContDiff ℝ ∞ F.symm)
    {base : ProjectionPlane} (idNear : (F : ProjectionPlane → ProjectionPlane) =ᶠ[𝓝 base] id)
    (x v w : ProjectionPlane) : 0 < pullPlaneDet v w →
      0 < pullPlaneDet (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  let D (p : ProjectionPlane) := fderiv ℝ F p
  let det (p : ProjectionPlane) := pullPlaneDet (D p (1,0)) (D p (0,1))
  have dh : Continuous D := s.continuous_fderiv (by simp)
  have cont : Continuous det := by unfold det pullPlaneDet; fun_prop
  have nonzero (p : ProjectionPlane) : det p ≠ 0 := by
    let J := fderiv ℝ F.symm (F p)
    have chain := ((j.differentiable (by simp) (F p)).hasFDerivAt).comp p ((s.differentiable (by simp) p).hasFDerivAt)
    have inverse : (F.symm ∘ F : ProjectionPlane → ProjectionPlane)=id := funext F.symm_apply_apply
    rw [inverse] at chain
    have eq : J.comp (D p)=ContinuousLinearMap.id ℝ ProjectionPlane := chain.unique (hasFDerivAt_id _)
    have eta (u : ProjectionPlane) : J (D p u)=u := congrArg (fun L : ProjectionPlane →L[ℝ] ProjectionPlane => L u) eq
    have m := frame_determinant J (D p (1,0)) (D p (0,1))
    rw [eta,eta] at m
    intro zero
    change pullPlaneDet (D p (1,0)) (D p (0,1))=0 at zero
    rw [zero,mul_zero] at m
    norm_num [pullPlaneDet] at m
  have pos : 0<det base := by
    have d : D base = ContinuousLinearMap.id ℝ ProjectionPlane := by
      rw [show D base = fderiv ℝ id base from idNear.fderiv_eq];exact fderiv_id
    simp [det,d,pullPlaneDet]
  have dp : 0<det x := by
    by_contra! h
    have iv := (isPreconnected_univ (α:=ProjectionPlane)).intermediate_value (mem_univ x) (mem_univ base) cont.continuousOn
    obtain ⟨p,_,hp⟩ := iv (show (0:ℝ) ∈ Icc (det x) (det base) from ⟨h,pos.le⟩)
    exact nonzero p hp
  intro h
  rw [frame_determinant]
  exact mul_pos dp h

theorem smooth_supported_orientation (H : AmbientIsotopy ProjectionPlane) (s : SmoothEnd H)
    {K : Set ProjectionPlane} (ck : IsCompact K) (support : Supported H K) (x v w : ProjectionPlane)
    (pos : 0<pullPlaneDet v w) :
    0 < pullPlaneDet (fderiv ℝ (H.homeomorph 1) x v) (fderiv ℝ (H.homeomorph 1) x w) := by
  have proper : K ≠ univ := fun eq => by rw [eq] at ck;exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ProjectionPlane)) (isCompact_univ_iff.mp ck)
  obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr proper
  exact smooth_orientation_of_fixed_germ _ s.1 s.2
    (Filter.mem_of_superset (ck.isClosed.isOpen_compl.mem_nhds hp) (fun z hz => support 1 z hz)) x v w pos

#print axioms smooth_supported_orientation
end
end KnotRemanence.MarkedPlane
