module
public import KnotRemanence.SignedHeightIsotopy
public import KnotRemanence.ResolutionTransport

@[expose] public section
namespace KnotRemanence
open Set Topology
open scoped ContDiff
noncomputable section
variable {J : Type*} [Fintype J]
local instance : DecidableEq J := Classical.decEq J

theorem smoothCrossingHeight_joint (p : J → ℝ) :
    ContDiff ℝ ∞ (fun q : (J → ℝ) × ℝ => smoothCrossingHeight p q.1 q.2) := by
  unfold smoothCrossingHeight crossingHeight
  apply ((crossingBump p).contDiff.comp contDiff_snd).mul
  apply ContDiff.sum
  intro j _
  apply ((contDiff_apply ℝ (fun _ : J => ℝ) j).comp contDiff_fst).mul
  apply contDiff_prod
  intro k _
  exact (contDiff_snd.sub contDiff_const).div_const _

theorem PlanarPairedCurve.resolutionLift_joint (C : PlanarPairedCurve J)
    (hs : ContDiff ℝ ∞ C.curve) :
    ContDiff ℝ ∞ (fun q : (J → ℝ) × ℝ => C.resolutionLift q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hs.fst.comp contDiff_snd
  · exact hs.snd.comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : (J → ℝ) × ℝ =>
      smoothCrossingHeight C.endpoints (fun p => if p.2 then -q.1 p.1 else q.1 p.1) q.2)
    apply (smoothCrossingHeight_joint C.endpoints).comp
      (f := fun q : (J → ℝ) × ℝ => ((fun p : J × Bool => if p.2 then -q.1 p.1 else q.1 p.1),q.2))
    apply ContDiff.prodMk _ contDiff_snd
    apply contDiff_pi.mpr
    intro j
    cases j with
    | mk j b =>
      cases b
      · exact (contDiff_apply ℝ (fun _ : J => ℝ) j).comp contDiff_fst
      · exact ((contDiff_apply ℝ (fun _ : J => ℝ) j).comp contDiff_fst).neg

theorem PlanarPairedCurve.resolutionLift_smooth (C : PlanarPairedCurve J)
    (hs : ContDiff ℝ ∞ C.curve) (a : J → ℝ) :
    ContDiff ℝ ∞ (C.resolutionLift a) :=
  C.resolutionLift_joint hs |>.comp (contDiff_const.prodMk contDiff_id)

/-- All amplitudes share the same tails. -/
theorem PlanarPairedCurve.resolutionLift_tail (C : PlanarPairedCurve J)
    (a : J → ℝ) (t : ℝ) (ht : 2 + ∑ j : J × Bool, |C.endpoints j| ≤ |t|) :
    C.resolutionLift a t = pullPoint (C.curve t).1 (C.curve t).2 0 := by
  unfold PlanarPairedCurve.resolutionLift
  rw [smoothCrossingHeight_outside _ _ _ ht]

def resolutionBit (b : Bool) : ℝ := if b then -1 else 1

theorem resolutionBit_ne_zero (b : Bool) : resolutionBit b ≠ 0 := by
  cases b <;> norm_num [resolutionBit]

/-- Fixed crossings retain their amplitudes; selected crossings vary independently. -/
def resolutionFaceAmplitude (s : Finset J) (base : J → ℝ) (x : s → ℝ) (j : J) : ℝ :=
  if h : j ∈ s then x ⟨j,h⟩ else base j

theorem resolutionFaceAmplitude_selected (s : Finset J) (base : J → ℝ) (x : s → ℝ)
    (j : s) : resolutionFaceAmplitude s base x j = x j := by
  simp [resolutionFaceAmplitude,j.property]

theorem resolutionFaceAmplitude_fixed (s : Finset J) (base : J → ℝ) (x : s → ℝ)
    (j : J) (hj : j ∉ s) : resolutionFaceAmplitude s base x j = base j := by
  simp [resolutionFaceAmplitude,hj]

theorem resolutionFaceAmplitude_smooth (s : Finset J) (base : J → ℝ) :
    ContDiff ℝ ∞ (resolutionFaceAmplitude s base) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j ∈ s
  · simpa [resolutionFaceAmplitude,hj] using (contDiff_apply ℝ (fun _ : s => ℝ) (⟨j,hj⟩ : s))
  · simpa [resolutionFaceAmplitude,hj] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : s → ℝ => base j))

/-- Every corner of a face is an embedded curve when the unselected
crossings are already resolved. -/
theorem PlanarPairedCurve.resolutionFace_corner (C : PlanarPairedCurve J)
    (hc : IsClosedMap C.curve) (s : Finset J) (base : J → ℝ)
    (hb : ∀ j ∉ s, base j ≠ 0) (x : s → Bool) :
    IsClosedEmbedding (C.resolutionLift
      (resolutionFaceAmplitude s base (fun j => resolutionBit (x j)))) := by
  apply C.resolutionLift_embedding hc
  intro j
  by_cases hj : j ∈ s
  · simpa [resolutionFaceAmplitude,hj] using resolutionBit_ne_zero (x ⟨j,hj⟩)
  · simpa [resolutionFaceAmplitude,hj] using hb j hj

/-- Taking a face and then a subface agrees pointwise with the direct
assignment. No isotopy or abstract compatibility hypothesis is required. -/
theorem resolutionFaceAmplitude_nested (s t : Finset J) (ht : t ⊆ s)
    (base : J → ℝ) (x : s → ℝ) (y : t → ℝ) :
    resolutionFaceAmplitude t (resolutionFaceAmplitude s base x) y =
      resolutionFaceAmplitude s base
        (fun j => if h : j.1 ∈ t then y ⟨j.1,h⟩ else x j) := by
  funext j
  by_cases h : j ∈ t
  · simp [resolutionFaceAmplitude,h,ht h]
  · by_cases hs : j ∈ s <;> simp [resolutionFaceAmplitude,h,hs]

/-- The transverse height gap at a labeled crossing is twice its amplitude. -/
theorem PlanarPairedCurve.resolutionLift_gap (C : PlanarPairedCurve J)
    (a : J → ℝ) (j : J) :
    C.resolutionLift a (C.endpoints (j,false)) 2 -
      C.resolutionLift a (C.endpoints (j,true)) 2 = 2*a j := by
  rw [C.resolutionLift_at,C.resolutionLift_at]
  simp
  ring

theorem PlanarPairedCurve.resolutionLift_projected_deriv (C : PlanarPairedCurve J)
    (hs : ContDiff ℝ ∞ C.curve) (a : J → ℝ) (t : ℝ) :
    pullProjection (deriv (C.resolutionLift a) t) = deriv C.curve t := by
  have hd := ((C.resolutionLift_smooth hs a).differentiable (by simp) t).hasDerivAt
  have hp := ((hasDerivAt_pi.mp hd) 0).prodMk ((hasDerivAt_pi.mp hd) 1)
  exact hp.deriv.symm

theorem PlanarPairedCurve.resolutionLift_regular (C : PlanarPairedCurve J)
    (hs : ContDiff ℝ ∞ C.curve) (hr : ∀ t, deriv C.curve t ≠ 0)
    (a : J → ℝ) (t : ℝ) : deriv (C.resolutionLift a) t ≠ 0 := by
  intro hz
  apply hr t
  rw [← C.resolutionLift_projected_deriv hs a t,hz]
  rfl

end
end KnotRemanence
