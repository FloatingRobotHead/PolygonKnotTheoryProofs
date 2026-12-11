import TameCurveGeometry

namespace KnotRemanence.Oriented.ClassicalTame
open Set Filter Topology SpatialOrderAudit
open scoped ContDiff
noncomputable section

theorem injective_period_of_embedding {f : ℝ → Point3}
    (emb : IsEmbedding (closedSource 1 0 f)) : InjOn f (Ico 0 1) := by
  intro s hs t ht eq
  have hs' : s ∈ Ico (0:ℝ) (0+1) := by simpa using hs
  have ht' : t ∈ Ico (0:ℝ) (0+1) := by simpa using ht
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico hs' ht').mp
  apply emb.injective
  simpa only [closedSource,AddCircle.liftIco_coe_apply hs',AddCircle.liftIco_coe_apply ht'] using eq

theorem projection_derivative {K : ℝ → Point3} (sm : ContDiff ℝ ∞ K) (t : ℝ) :
    deriv (pullProjection ∘ K) t = (sourceVelocity K t 0, sourceVelocity K t 1) := by
  have dx := ((contDiff_pi.mp sm 0).differentiable (by simp)).differentiableAt (x:=t)
  have dy := ((contDiff_pi.mp sm 1).differentiable (by simp)).differentiableAt (x:=t)
  exact (dx.hasDerivAt.prodMk dy.hasDerivAt).deriv


/-- Every ordinary cubical resolution is an embedded, tame oriented knot,
regardless of the chosen smooth height function. -/
theorem resolved_tame {m : ℕ} (C : ClosedCrossingCube m) (b : Cube m) : IsTame (resolved C b) := by
  let f := fun t => pullPoint (C.shadow t).1 (C.shadow t).2 (C.height b t)
  have sm : ContDiff ℝ ∞ f := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact C.smooth.fst
    · exact C.smooth.snd
    · exact C.heightSmooth b
  have per : Function.Periodic f 1 := fun t => by simp [f,C.periodic t,C.heightPeriodic b t]
  apply regular_curve_tame per (injective_period_of_embedding (resolved_embedding C b)) (sm.of_le (by simp))
  intro t h
  have xy : pullProjection ∘ f = C.shadow := rfl
  have vel := projection_derivative sm t
  rw [xy,h] at vel
  exact C.regular t vel

#print axioms resolved_tame
end
end KnotRemanence.Oriented.ClassicalTame
