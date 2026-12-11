import SmoothSmallDisplacement
import CompactChartMotion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric CompactChartMotion
open scoped ContDiff NNReal
noncomputable section

/-- A smooth-ended ambient isotopy preserving every horizontal line and
agreeing with the prescribed translation on a neighborhood of the marked
point. -/
def AxisMotion (K : Set ProjectionPlane) (b c : ℝ) : Prop :=
  ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧ Supported H K ∧
    (∀ t (p : ProjectionPlane), (H.homeomorph t p).2 = p.2) ∧
    ∀ᶠ p : ProjectionPlane in 𝓝 (b,0), H.homeomorph 1 p = p + (c-b,0)

theorem AxisMotion.refl (K : Set ProjectionPlane) (b : ℝ) : AxisMotion K b b := by
  refine ⟨AmbientIsotopy.refl _,⟨contDiff_id,contDiff_id⟩,fun _ _ _ => rfl,fun _ _ => rfl,?_⟩
  exact Filter.Eventually.of_forall (by intro p; change p = p+(b-b,0); simp)

theorem AxisMotion.trans {a b c : ℝ} {K : Set ProjectionPlane} (ab : AxisMotion K a b)
    (bc : AxisMotion K b c) : AxisMotion K a c := by
  obtain ⟨H,s,h,hy,hx⟩ := ab
  obtain ⟨G,r,g,gy,gx⟩ := bc
  have center : H.homeomorph 1 (a,0) = ((b,0) : ProjectionPlane) :=
    hx.self_of_nhds.trans (by ext <;> simp)
  refine ⟨H.trans G,s.trans r,fun t x n => (congrArg (G.homeomorph t) (h t x n)).trans (g t x n),
    fun t p => (gy t _).trans (hy t p),?_⟩
  have tend : Tendsto (H.homeomorph 1) (𝓝 (a,0)) (𝓝 (b,0)) := by
    simpa only [center] using ((H.homeomorph 1).continuous.continuousAt (x := (a,0))).tendsto
  filter_upwards [hx,tend.eventually gx] with p hp gp
  change G.homeomorph 1 (H.homeomorph 1 p) = _
  rw [gp,hp]; ext <;> simp; ring

theorem AxisMotion.symm {b c : ℝ} {K : Set ProjectionPlane} (bc : AxisMotion K b c) : AxisMotion K c b := by
  obtain ⟨H,s,sup,hy,hx⟩ := bc
  have center : (H.homeomorph 1).symm (c,0) = ((b,0) : ProjectionPlane) := by
    apply (H.homeomorph 1).symm_apply_eq.mpr
    rw [hx.self_of_nhds]; ext <;> simp
  refine ⟨H.symm,s.symm,symm_supported H K sup,?_,?_⟩
  · intro t p
    have h := (hy t ((H.homeomorph t).symm p)).symm
    change ((H.homeomorph t).symm p).2 = p.2
    simpa only [Homeomorph.apply_symm_apply] using h
  · have tend : Tendsto ((H.homeomorph 1).symm) (𝓝 (c,0)) (𝓝 (b,0)) := by
      simpa only [center] using ((H.homeomorph 1).symm.continuous.continuousAt (x := (c,0))).tendsto
    filter_upwards [tend.eventually hx] with p h
    change (H.homeomorph 1).symm p = _
    rw [Homeomorph.apply_symm_apply] at h
    calc
      _ = ((H.homeomorph 1).symm p + (c-b,0)) + (b-c,0) := by ext <;> simp <;> ring
      _ = _ := by rw [←h]

private theorem axis_near {s : ℝ} {K : Set ProjectionPlane} (nb : K ∈ 𝓝 (s,0)) :
    ∀ᶠ t in 𝓝 s, AxisMotion K s t := by
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp nb
  let B : ContDiffBump ((s,0):ProjectionPlane) := ⟨r/2,r,by positivity,by linarith⟩
  obtain ⟨C,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport B.hasCompactSupport
    (B.contDiff : ContDiff ℝ ∞ (B : ProjectionPlane → ℝ)) (by simp)
  have small : ∀ᶠ t : ℝ in 𝓝 s, |t-s| * (C:ℝ) < 1 := by
    have hc : Continuous (fun t : ℝ => |t-s| * (C:ℝ)) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [small] with t ht
  let d (p : ProjectionPlane) := ((t-s)*B p,(0:ℝ))
  have ds : ContDiff ℝ ∞ d := (contDiff_const.mul B.contDiff).prodMk contDiff_const
  have lip₁ : LipschitzWith (‖t-s‖₊*C) (fun p => (t-s)*B p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,←mul_sub,abs_mul]
    change |t-s| * |B x - B y| ≤ (|t-s| * (C:ℝ))*dist x y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) (abs_nonneg _)
  have lip₂ : LipschitzWith (‖t-s‖₊*C) d := by
    have z : LipschitzWith (‖t-s‖₊*C) (fun _ : ProjectionPlane => (0:ℝ)) := (LipschitzWith.const _).weaken (by positivity)
    simpa [d,smul_eq_mul] using lip₁.prodMk z
  obtain ⟨H,sm,act⟩ := smooth_ambient_displacement d ds (k := ‖t-s‖₊*C)
    (by exact ht) lip₂
  refine ⟨H,sm,?_,?_,?_⟩
  · intro u p out
    have z : B p = 0 := B.zero_of_le_dist (le_of_not_gt (fun h => out (inc h)))
    rw [act]; simp [d,z]
  · intro u p
    rw [act]; simp [d]
  · filter_upwards [B.eventuallyEq_one] with p hp
    rw [act]; simp [d,show B p = 1 from hp]

/-- A fully smooth horizontal slider in an arbitrary allowed plane region
containing the straight segment between the source and target. In a whole
neighborhood of the free tip its action is translation. -/
theorem smooth_axis_motion (K : Set ProjectionPlane) {a b : ℝ}
    (room : ∀ t : unitInterval, K ∈ 𝓝 (((1-(t:ℝ))*a+(t:ℝ)*b),0)) : AxisMotion K a b := by
  let path (t : unitInterval) := (1-(t:ℝ))*a+(t:ℝ)*b
  have pc : Continuous path := by unfold path; fun_prop
  let U : Set unitInterval := {t | AxisMotion K a (path t)}
  have near (s : unitInterval) : ∀ᶠ t in 𝓝 s, t ∈ U ↔ s ∈ U := by
    filter_upwards [pc.continuousAt.eventually (axis_near (room s))] with t h
    exact ⟨fun ht => ht.trans h.symm,fun hs => hs.trans h⟩
  have clopen : IsClopen U := by
    constructor
    · rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro s hs; filter_upwards [near s] with x h; exact fun hx => hs (h.mp hx)
    · rw [isOpen_iff_mem_nhds]; intro s hs; filter_upwards [near s] with x h; exact h.mpr hs
  have initial : (0:unitInterval) ∈ U := by simpa [U,path] using AxisMotion.refl K a
  have last : (1:unitInterval) ∈ U := (clopen.eq_univ ⟨_,initial⟩).symm.subset (mem_univ _)
  simpa [U,path] using last

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.smooth_axis_motion
