import PeriodicRoundedShadow
import LiftPlanarMotion
namespace KnotRemanence.PolygonRounding
open Set Filter Topology Classical
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable (P : CyclicPolygon I Point3) (N : Point3) (j : Fin 3)
def vz (i : I) := axialLongLinear N j (P.point i) 2
def ez (i : I) (t : ℝ) := vz P N j i + t*(vz P N j (P.next i)-vz P N j i)

/-- Height of the plane through the three consecutive space vertices, as an
affine function of the projection. -/
def affineZ (i : I) (p : Plane) : ℝ :=
  let q := readChart (vertex P N j i) (incoming P N j i) (outgoing P N j i) p
  let iz := vz P N j i - vz P N j (P.next.symm i)
  let oz := vz P N j (P.next i) - vz P N j i
  vz P N j i + q.1*iz + q.2*(oz-iz)

theorem affineZ_smooth (i : I) : ContDiff ℝ ∞ (affineZ P N j i) := by
  unfold affineZ readChart
  fun_prop

theorem affineZ_bend (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) (i : I) (s : ℝ) :
    affineZ P N j i (bend P N j i s) =
      if s ≤ 0 then vz P N j i + s*(vz P N j i-vz P N j (P.next.symm i))
      else ez P N j i s := by
  have hd : pullPlaneDet (incoming P N j i) (outgoing P N j i) ≠ 0 := by
    simpa [incoming,outgoing] using corner_det P N j g hj (P.next.symm i)
  let e := chart (vertex P N j i) (incoming P N j i) (outgoing P N j i) hd
  have back : readChart (vertex P N j i) (incoming P N j i) (outgoing P N j i) (bend P N j i s) = (s,CornerSmoothing.corner 0 1 s) := by
    rw [bend,← chart_corner _ _ _ hd]; exact e.symm_apply_apply _
  unfold affineZ
  rw [back]
  by_cases h : s ≤ 0
  · simp [CornerSmoothing.corner,h]
  · simp [CornerSmoothing.corner,h,le_of_lt (lt_of_not_ge h),ez]; ring

theorem affineZ_edge (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) (i : I) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    affineZ P N j i (edge P N j i t) = ez P N j i t ∧
    affineZ P N j (P.next i) (edge P N j i t) = ez P N j i t := by
  constructor
  · rw [← bend_start P N j i ht.1,affineZ_bend P N j g hj]
    split
    · have : t=0 := le_antisymm (by assumption) ht.1
      subst t; simp [ez]
    · rfl
  · rw [← bend_end P N j i ht.2,affineZ_bend P N j g hj]
    simp [sub_nonpos.mpr ht.2,ez]
    ring

/-- The full spatial rounding, before the long-cut transformation. The motion
retains the original parameter and preserves every projected coincidence
through a single planar homeomorphism. It fixes whole vertical fibers over an
open neighborhood of the protected set, at every time. -/
theorem round_space (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (a : I) (K : Set Plane) (hK : IsClosed K) (avoids : ∀ i, vertex P N j i ∉ K) :
    ∃ (H : AmbientIsotopy PullSpace) (B : AmbientIsotopy Plane),
      (∀ τ p, pullProjection (H.homeomorph τ p) = B.homeomorph τ (pullProjection p)) ∧
      (∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ ∀ τ p, pullProjection p ∈ V → H.homeomorph τ p = p) ∧
      ContDiff ℝ ∞ (fun t => H.homeomorph 1 (P.axialParam a N j t)) ∧
      ∀ t, deriv (fun s => pullProjection (H.homeomorph 1 (P.axialParam a N j s))) t ≠ 0 := by
  obtain ⟨R⟩ := round_polygon P N j g hj K hK avoids
  obtain ⟨A,first,last,V,hV,KV,Vfix⟩ := R.stages
  let l := affineZ P N j
  let d (τ : unitInterval) (p : Plane) := ∑ i, (l i ((A i).homeomorph τ p)-l i p)
  have ds : Continuous (fun z : unitInterval × Plane => d z.1 z.2) := by
    apply continuous_finsetSum
    intro i _
    exact ((affineZ_smooth P N j i).continuous.comp (A i).continuous).sub
      ((affineZ_smooth P N j i).continuous.comp continuous_snd)
  have zero (p : Plane) : d 0 p = 0 := by simp [d,AmbientIsotopy.start]
  let H := liftMotion R.motion d ds zero
  have pr (τ p) : pullProjection (H.homeomorph τ p) = R.motion.homeomorph τ (pullProjection p) := rfl
  have height (τ p) : (H.homeomorph τ p) 2 = p 2 + d τ (pullProjection p) := rfl
  obtain ⟨W,hW,KW,Wfix⟩ := R.fixedNear
  refine ⟨H,R.motion,pr,⟨V ∩ W,hV.inter hW,fun p hp => ⟨KV hp,KW hp⟩,?_⟩,?_,(R.smooth_regular a).2⟩
  · intro τ p hp
    have d0 : d τ (pullProjection p) = 0 := by simp [d,fun i => Vfix τ i _ hp.1]
    apply planeHeightCoordinates.injective
    apply Prod.ext
    · exact (pr τ p).trans (Wfix τ _ hp.2)
    · change (H.homeomorph τ p) 2 = p 2
      rw [height,d0,add_zero]
  let F (t : ℝ) := H.homeomorph 1 (P.axialParam a N j t)
  let G (i : I) (s : ℝ) := pullPoint (R.arc i s).1 (R.arc i s).2 (l i (R.arc i s))
  have hsG (i : I) : ContDiff ℝ ∞ (G i) := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact contDiff_fst.comp (R.smooth i)
    · exact contDiff_snd.comp (R.smooth i)
    · exact (affineZ_smooth P N j i).comp (R.smooth i)
  have rg (i : I) (s : ℝ) : deriv (G i) s ≠ 0 := by
    intro hz
    let π : PullSpace →L[ℝ] Plane := (ContinuousLinearMap.proj (0:Fin 3)).prod (ContinuousLinearMap.proj (1:Fin 3))
    have diff := π.hasFDerivAt.comp_hasDerivAt s (((hsG i).differentiable (by simp) s).hasDerivAt)
    change HasDerivAt (R.arc i) _ s at diff
    exact R.regular i s (by rw [diff.deriv,hz,map_zero])
  have fp : Function.Periodic F 1 := fun t => congrArg (fun p => H.homeomorph 1 (axialLongLinear N j p))
    (P.periodicParam_periodic a t)
  have apply_on (i k : I) (t : ℝ) (ht : t ∈ Icc 0 1)
      (row : ∀ m, (A m).homeomorph 1 (edge P N j i t) =
        if m=k then R.motion.homeomorph 1 (edge P N j i t) else edge P N j i t)
      (oldZ : l k (edge P N j i t) = ez P N j i t) :
      (F (P.edgeTime a i t)) 2 = l k (R.curve a (P.edgeTime a i t)) := by
    let p := edge P N j i t
    have dz : d 1 p = l k (R.motion.homeomorph 1 p)-l k p := by
      unfold d
      rw [Finset.sum_eq_single k]
      · simp [p,row]
      · intro m _ ne
        simp [p,row,ne]
      · simp
    have zedge : P.axialParam a N j (P.edgeTime a i t) 2 = ez P N j i t := by
      rw [CyclicPolygon.axialParam,P.periodicParam_edge a i (⟨t,ht⟩ : unitInterval),lineMap_eq_edgePoint]
      simp only [edgePoint,map_add,map_smul,map_sub]; rfl
    change (H.homeomorph 1 _) 2 = _
    rw [height,zedge]
    change ez P N j i t + d 1 (shadow P N j a _) = l k (R.motion.homeomorph 1 (shadow P N j a _))
    rw [shadow_edge P N j a i ht,dz]
    dsimp [p]
    rw [oldZ]; abel
  have edgeForms (i : I) (t : ℝ) (ht : t ∈ Icc 0 1) :
      (t ≤ 3/4 → (F (P.edgeTime a i t)) 2 = l i (R.curve a (P.edgeTime a i t))) ∧
      (1/4 ≤ t → (F (P.edgeTime a i t)) 2 = l (P.next i) (R.curve a (P.edgeTime a i t))) := by
    have oz := affineZ_edge P N j g hj i ht
    have mid (lo : 1/4 ≤ t) (hi : t ≤ 3/4) : R.curve a (P.edgeTime a i t) = edge P N j i t := by
      rw [R.arc_at_edge a i ⟨by linarith,hi⟩,R.unchanged,bend_start P N j i ht.1]
      rwa [abs_of_nonneg ht.1]
    by_cases left : t ≤ 1/2
    · have e := apply_on i i t ht (first i t ⟨ht.1,left⟩) oz.1
      refine ⟨fun _ => e,fun lo => ?_⟩
      rw [mid lo (by linarith)] at e ⊢
      exact e.trans (oz.1.trans oz.2.symm)
    · have e := apply_on i (P.next i) t ht (last i t ⟨(lt_of_not_ge left).le,ht.2⟩) oz.2
      refine ⟨fun hi => ?_,fun _ => e⟩
      rw [mid (by linarith) hi] at e ⊢
      exact e.trans (oz.2.trans oz.1.symm)
  apply (periodic_of_edge_charts P a F G fp hsG rg ?_).1
  intro i s hs
  have pair := R.arc_at_edge a i hs
  apply planeHeightCoordinates.injective
  apply Prod.ext
  · exact pair
  · change (F _) 2 = l i (R.arc i s)
    rw [← pair]
    by_cases pos : 0 ≤ s
    · exact (edgeForms i s ⟨pos,by linarith [hs.2]⟩).1 hs.2
    · let k := P.next.symm i
      have ek : P.next k = i := P.next.apply_symm_apply i
      have c₁ := clock_next P F fp a k s
      have c₂ := clock_next P (R.curve a) (R.period a) a k s
      rw [ek] at c₁ c₂
      rw [c₁,c₂,← ek]
      exact (edgeForms k (1+s) ⟨by linarith [hs.1],by linarith⟩).2 (by linarith [hs.1])

end
end KnotRemanence.PolygonRounding
