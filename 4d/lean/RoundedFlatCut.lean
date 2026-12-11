import DeletionPolygonRounding
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable {P : CyclicPolygon I Point3} {N : Point3} {j : Fin 3} {a : I}

private theorem complexLinear_regular {z : ℂ} (hz : z ≠ 0) {u : Plane} (hu : u ≠ 0) :
    cutFramePlanarLinear z u ≠ 0 := by
  intro h
  have hc : z * (⟨u.1,u.2⟩ : ℂ) = 0 := by
    apply Complex.ext
    · exact congrArg Prod.fst h
    · simpa [Complex.mul_im,cutFramePlanarLinear,add_comm,mul_comm] using congrArg Prod.snd h
  have u0 := (mul_eq_zero.mp hc).resolve_left hz
  exact hu (Prod.ext (congrArg Complex.re u0) (congrArg Complex.im u0))

def framed (D : PolygonLongCut P a N j) (f : ℝ → PullSpace) (s : ℝ) :=
  D.frame.homeomorph 1 (f (D.cut+s)) - D.frame.homeomorph 1 (f D.cut)

theorem framed_fibers (D : PolygonLongCut P a N j) (f : ℝ → PullSpace) (s t : ℝ) :
    pullProjection (framed D f s) = pullProjection (framed D f t) ↔
      pullProjection (f (D.cut+s)) = pullProjection (f (D.cut+t)) := by
  have sub (u v w : PullSpace) : pullProjection (u-w) = pullProjection (v-w) ↔
    pullProjection u = pullProjection v := by
    change (u 0-w 0,u 1-w 1) = (v 0-w 0,v 1-w 1) ↔ (u 0,u 1) = (v 0,v 1)
    simp only [Prod.mk.injEq,sub_left_inj]
  rw [framed,framed,sub]
  exact cutFrame_same_fibers _ _ _ _ _

theorem framed_smooth_regular (D : PolygonLongCut P a N j) (M : RoundedClosed P N j a D.cut) :
    ContDiff ℝ ∞ (framed D M.f) ∧ ∀ s, deriv (pullProjection ∘ framed D M.f) s ≠ 0 := by
  let F := fun t => M.f (D.cut+t)
  have smF : ContDiff ℝ ∞ F := M.smooth.comp (contDiff_const.add contDiff_id)
  have framedSm : ContDiff ℝ ∞ (framed D M.f) := by
    apply ContDiff.sub _ contDiff_const
    change ContDiff ℝ ∞ (fun z => (cutFrame _ _ _).homeomorph 1 (F z))
    simp_rw [cutFrame_endpoint]
    apply contDiff_pi.mpr
    intro k
    fin_cases k <;> simp [pullPoint,pullComplex,Complex.mul_re,Complex.mul_im,Pi.sub_apply] <;>
      fun_prop (disch := exact (contDiff_pi.mp smF) _)
  refine ⟨framedSm,fun s => ?_⟩
  let u := deriv (pullProjection ∘ M.f) (D.cut+s)
  have smoothP : ContDiff ℝ ∞ (pullProjection ∘ M.f) :=
    ((contDiff_pi.mp M.smooth) 0).prodMk ((contDiff_pi.mp M.smooth) 1)
  have ds : HasDerivAt (pullProjection ∘ F) u s := by
    simpa [F,u,Function.comp_def] using
      (((smoothP.differentiable (by simp) (D.cut+s)).hasDerivAt).scomp s ((hasDerivAt_id s).const_add D.cut))
  have h0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s ds
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s ds
  have der := (cutFrame_projected_tangent (P.axialParam a N j 0) (P.axialVelocity a N j)
    D.velocity_ne F u h0 h1).sub_const (pullProjection (D.frame.homeomorph 1 (M.f D.cut)))
  change HasDerivAt (pullProjection ∘ framed D M.f) _ s at der
  rw [der.deriv]
  exact complexLinear_regular (cutFrameMultiplier_ne_zero D.velocity_ne 1) (M.regular _)

theorem rounded_flat_cut (D : PolygonLongCut P a N j) (M : RoundedClosed P N j a D.cut) (hj : N j ≠ 0) :
    ∃ A : FlatCutCurve, A.curve = framed D M.f ∧ ContDiff ℝ ∞ A.curve ∧
      (∀ s, deriv (pullProjection ∘ A.curve) s ≠ 0) ∧
      (∀ s t, pullProjection (A.curve s) = pullProjection (A.curve t) ↔
        pullProjection (D.arc.curve s) = pullProjection (D.arc.curve t)) ∧
      ∀ t ∈ P.projectedVisitSet a N, A.curve =ᶠ[𝓝 (t-D.cut)] D.arc.curve := by
  let F := framed D M.f
  let old := P.axialParam a N j
  have oldeq : D.arc.curve = framed D old := funext D.source
  have germ := M.germs D.cut (Finset.mem_insert_self ..)
  have shift {s : ℝ} (h : M.f =ᶠ[𝓝 (D.cut+s)] old) : F =ᶠ[𝓝 s] D.arc.curve := by
    have hh := (continuous_const.add continuous_id : Continuous (fun t : ℝ => D.cut+t)).continuousAt.eventually h
    filter_upwards [hh] with u hu
    change D.frame.homeomorph 1 _ - D.frame.homeomorph 1 _ = _
    change M.f (D.cut+u) = old (D.cut+u) at hu
    rw [D.source,hu,germ.self_of_nhds]; rfl
  have at0 : F =ᶠ[𝓝 0] D.arc.curve := shift (by simpa using germ)
  have at1 : F =ᶠ[𝓝 1] D.arc.curve := by
    apply shift
    have sub : Continuous (fun z : ℝ => z-1) := continuous_id.sub continuous_const
    have gg : M.f =ᶠ[𝓝 ((D.cut+1)-1)] old := by simpa using germ
    filter_upwards [sub.continuousAt.eventually gg] with u hu
    have per := M.periodic (u-1)
    have oper := congrArg (axialLongLinear N j) (P.periodicParam_periodic a (u-1))
    simp only [sub_add_cancel] at per oper
    exact per.trans (hu.trans oper.symm)
  obtain ⟨r₀,p₀,h₀⟩ := Metric.mem_nhds_iff.mp at0
  obtain ⟨r₁,p₁,h₁⟩ := Metric.mem_nhds_iff.mp at1
  let R := max (max (r₀⁻¹+1) (r₁⁻¹+1)) D.arc.radius
  have hR : 2 < R := D.arc.radius_gt.trans_le (le_max_right ..)
  have pos : 0 < R := by linarith
  have lr₀ : R⁻¹ < r₀ := (inv_lt_comm₀ pos p₀).2
    (lt_of_lt_of_le (lt_add_one _) ((le_max_left ..).trans (le_max_left ..)))
  have lr₁ : R⁻¹ < r₁ := (inv_lt_comm₀ pos p₁).2
    (lt_of_lt_of_le (lt_add_one _) ((le_max_right ..).trans (le_max_left ..)))
  have leR : R⁻¹ ≤ D.arc.radius⁻¹ := (inv_le_inv₀ pos (by linarith [D.arc.radius_gt])).mpr (le_max_right ..)
  have pairs (s t : ℝ) : pullProjection (F s) = pullProjection (F t) ↔
      pullProjection (D.arc.curve s) = pullProjection (D.arc.curve t) := by
    rw [oldeq,framed_fibers D M.f,framed_fibers D old]
    exact (M.fibers _ _).trans (axialLongLinear_same_fibers hj _ _).symm
  obtain ⟨sm,rg⟩ := framed_smooth_regular D M
  let A : FlatCutCurve := {
    curve := F
    continuousOn := sm.continuous.continuousOn
    injectiveOn := by
      intro s hs t ht he
      have e := (D.frame.homeomorph 1).injective (sub_left_inj.mp he)
      rw [← cutWrap_periodic M.periodic D.cut s,← cutWrap_periodic M.periodic D.cut t] at e
      exact cutWrap_injectiveOn hs ht (M.embeddingOnPeriod (cutWrap_mem D.cut_interior hs) (cutWrap_mem D.cut_interior ht) e)
    radius := R
    radius_gt := hR
    start := by
      intro s hs
      have hit : s ∈ Metric.ball 0 r₀ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt lr₀
      exact (h₀ hit : F s=D.arc.curve s).trans (D.arc.start s ⟨hs.1,hs.2.trans leR⟩)
    finish := by
      intro s hs
      have hit : s ∈ Metric.ball 1 r₁ := by rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1]
      exact (h₁ hit : F s=D.arc.curve s).trans (D.arc.finish s ⟨by linarith [hs.1],hs.2⟩)
    offCut := by
      intro s hs
      by_contra! he
      have zero : pullProjection (F s) = (0,0) := by
        change (F s) 0 ^2 + (F s) 1 ^2 ≤ 0 at he
        apply Prod.ext
        · change (F s) 0 = 0; nlinarith [sq_nonneg ((F s) 1)]
        · change (F s) 1 = 0; nlinarith [sq_nonneg ((F s) 0)]
      have st : F 0 = 0 := at0.self_of_nhds.trans D.arc.at_zero
      have oldzero := (pairs s 0).mp (by rw [st,zero]; rfl)
      rw [D.arc.at_zero] at oldzero
      have z₀ := congrArg Prod.fst oldzero
      have z₁ := congrArg Prod.snd oldzero
      change (D.arc.curve s) 0 = 0 at z₀
      change (D.arc.curve s) 1 = 0 at z₁
      have hp := D.arc.offCut s hs
      simp [cutPlaneSquare,z₀,z₁] at hp }
  refine ⟨A,rfl,sm,rg,pairs,fun t ht => shift ?_⟩
  rw [add_sub_cancel]
  exact M.germs t (Finset.mem_insert_of_mem ht)
end
end KnotRemanence.PolygonRounding
