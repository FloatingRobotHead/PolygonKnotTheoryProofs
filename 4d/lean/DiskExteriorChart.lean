import OutsideMarkedPoint
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology OnePoint
noncomputable section

def normSquare (p : ProjectionPlane) := p.1^2+p.2^2
def diskPower (r : ℝ) (p : ProjectionPlane) := (p.1-r)^2+p.2^2-r^2
def diskChart (r : ℝ) (p : ProjectionPlane) : ProjectionPlane :=
  ((cutPlanarMap p).1+(2*r)⁻¹,(cutPlanarMap p).2)

theorem norm_cont : Continuous normSquare := by unfold normSquare; fun_prop

theorem diskChart_first {r : ℝ} (rpos : 0<r) {p : ProjectionPlane} (away : 0<normSquare p) :
    (diskChart r p).1 = diskPower r p/(2*r*normSquare p) := by
  change -p.1/normSquare p + (2*r)⁻¹ = _
  field_simp
  unfold diskPower normSquare; ring

theorem diskChart_cont {p : ℝ → ProjectionPlane} (hp : Continuous p) (r : ℝ)
    (away : ∀ t, 0<normSquare (p t)) : Continuous (diskChart r ∘ p) := by
  change Continuous (fun t => (-(p t).1/normSquare (p t)+(2*r)⁻¹,(p t).2/normSquare (p t)))
  exact (((hp.fst.neg.div (norm_cont.comp hp) (fun t => (away t).ne')).add continuous_const).prodMk
    (hp.snd.div (norm_cont.comp hp) (fun t => (away t).ne')))

private def scaleHeight (ε : ℝ) (h : 0<ε) : AmbientIsotopy PullSpace :=
  verticalAffineIsotopy (fun p => max ε (normSquare p)) (fun _ => 0)
    (continuous_const.max norm_cont) continuous_const (fun _ => h.trans_le (le_max_left _ _))

def diskChartPole (r : ℝ) := pullPoint (2*r)⁻¹ 0 0

/-- Height rescaling followed by reflected inversion and an abscissa translation.
For bounded curves avoiding the pole, this applies the planar disk chart and
retains the original spatial height on every point of the curves. -/
def diskMotion (ε C r : ℝ) (ep : 0<ε) : AmbientIsotopy (OnePoint PullSpace) :=
  ((scaleHeight ε ep).onePoint.trans (cutAmbientIsotopy C)).trans (cutTranslation (diskChartPole r)).onePoint

theorem diskMotion_apply {ε C r : ℝ} (ep : 0<ε) (p : ProjectionPlane) (z : ℝ)
    (away : ε ≤ normSquare p) (height : normSquare p*z^2 ≤ C^2) :
    (diskMotion ε C r ep).homeomorph 1 (pullPoint p.1 p.2 z : OnePoint PullSpace) =
      (pullPoint (diskChart r p).1 (diskChart r p).2 z : OnePoint PullSpace) := by
  let u := pullPoint p.1 p.2 (normSquare p*z)
  have nz : 0<normSquare p := ep.trans_le away
  have sc : (scaleHeight ε ep).homeomorph 1 (pullPoint p.1 p.2 z) = u := by
    unfold scaleHeight
    rw [verticalAffineIsotopy_end]
    change pullPoint p.1 p.2 (max ε (normSquare p)*z+0) = _
    rw [max_eq_right away,add_zero]
  have ps : cutPlaneSquare u = normSquare p := rfl
  have un : u ≠ 0 := by
    intro eq
    have hz := ps.symm.trans (congrArg cutPlaneSquare eq)
    simp [cutPlaneSquare] at hz
    exact nz.ne' hz
  have den : cutDenominator C u = normSquare p := by
    rw [cutDenominator_eq_plane,ps]
    change (normSquare p*z)^2 ≤ C^2*normSquare p
    nlinarith only [mul_le_mul_of_nonneg_left height nz.le]
  change (cutTranslation (diskChartPole r)).onePoint.homeomorph 1 ((cutAmbientIsotopy C).homeomorph 1
    (((scaleHeight ε ep).homeomorph 1 (pullPoint p.1 p.2 z) : PullSpace) : OnePoint PullSpace)) = _
  rw [sc,cutAmbient_finite C un]
  apply congrArg (fun x : PullSpace => (x : OnePoint PullSpace))
  change cutInversion C u+((1:unitInterval):ℝ) • diskChartPole r = _
  rw [show ((1:unitInterval):ℝ)=1 from rfl,one_smul]
  unfold cutInversion; rw [den]
  funext i; fin_cases i
  · change (normSquare p)⁻¹ * (-p.1) + (2*r)⁻¹ = -p.1/normSquare p+(2*r)⁻¹
    ring
  · change (normSquare p)⁻¹*p.2+0 = p.2/normSquare p
    ring
  · change (normSquare p)⁻¹*(normSquare p*z)+0 = z
    field_simp <;> ring

private theorem inversion_infty (C : ℝ) :
    (cutAmbientIsotopy C).homeomorph 1 ∞ = ((0 : PullSpace) : OnePoint PullSpace) := by
  obtain ⟨u,eq⟩ := ((cutAmbientIsotopy C).homeomorph 1).surjective ((0:PullSpace):OnePoint PullSpace)
  cases u using OnePoint.rec with
  | infty => exact eq
  | coe p =>
    by_cases hp : p=0
    · subst p; rw [cutAmbient_origin] at eq
      exact (OnePoint.coe_ne_infty _ eq.symm).elim
    · rw [cutAmbient_finite C hp] at eq
      have ez := OnePoint.coe_injective eq
      have ie := congrArg (cutInversion C) ez
      rw [cutInversion_involutive] at ie
      have zero : cutInversion C 0=0 := by
        unfold cutInversion cutReflect; simp [pullPoint]
      exact (hp (ie.trans zero)).elim

theorem diskMotion_infty {ε : ℝ} (ep : 0<ε) (C r : ℝ) :
    (diskMotion ε C r ep).homeomorph 1 ∞ = (diskChartPole r : OnePoint PullSpace) := by
  change (cutTranslation (diskChartPole r)).onePoint.homeomorph 1 ((cutAmbientIsotopy C).homeomorph 1 ∞) = _
  rw [inversion_infty]
  apply congrArg (fun x : PullSpace => (x : OnePoint PullSpace))
  change (0:PullSpace) + ((1:unitInterval):ℝ) • diskChartPole r = _
  simp

#print axioms diskMotion_apply
#print axioms diskMotion_infty
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
