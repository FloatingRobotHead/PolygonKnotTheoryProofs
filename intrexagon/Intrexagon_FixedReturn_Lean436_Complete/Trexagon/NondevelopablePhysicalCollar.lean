import TrexagonCompat
import NondevelopableWallFaces
import NondevelopableBoundaryCollarMetric
import FiniteSupportedDisplacements

namespace Trefoil.Nondevelopable
open Set Metric
open scoped Topology NNReal
noncomputable section

namespace RulingFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

noncomputable def comparisonLinear (m p r l e : ℝ) : Space →L[ℝ] (ℝ × ℂ) :=
  ((2*r)⁻¹ • F.longitudinal m).prod
    ((Complex.ofRealCLM.comp (l • F.coord 1))+
      Complex.I • (Complex.ofRealCLM.comp (e • (F.coord 2-p • F.coord 1))))

noncomputable def comparisonFiber (m p l e : ℝ) : ℂ →L[ℝ] Space :=
  F.coordinatesEquiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(-m/l) • Complex.reCLM,
      l⁻¹ • Complex.reCLM,e⁻¹ • Complex.imCLM+(p/l) • Complex.reCLM])

theorem comparisonLinear_apply (m p r l e : ℝ) (X : Space) :
    F.comparisonLinear m p r l e X =
      ((2*r)⁻¹*(F.coord 0 X+m*F.coord 1 X),
        comparisonScreen l e p (F.coord 1 X) (F.coord 2 X)) := by
  rfl

theorem comparisonFiber_apply (m p l e : ℝ) (z : ℂ) :
    F.comparisonFiber m p l e z=F.coordinatesEquiv.symm
      ![-m*(z.re/l),z.re/l,z.im/e+p*(z.re/l)] := by
  apply congrArg F.coordinatesEquiv.symm
  ext i
  fin_cases i <;> simp [comparisonFiber,div_eq_mul_inv] <;> ring

theorem comparisonChart_difference (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0) (X Y : Space) :
    F.comparisonChart m p r l e rn ln en X-
      F.comparisonChart m p r l e rn ln en Y =
      F.comparisonLinear m p r l e (X-Y) := by
  rw [F.comparisonChart_apply,F.comparisonChart_apply,F.comparisonLinear_apply]
  apply Prod.ext
  · simp only [Prod.fst_sub,map_sub]
    field_simp <;> ring
  · apply Complex.ext <;>
      simp only [Prod.snd_sub,Complex.sub_re,Complex.sub_im,
        comparisonScreen_re,comparisonScreen_im,map_sub] <;> ring

theorem comparisonChart_lipschitz (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0) :
    LipschitzWith ‖F.comparisonLinear m p r l e‖₊
      (F.comparisonChart m p r l e rn ln en) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [dist_eq_norm,F.comparisonChart_difference,dist_eq_norm]
  exact (F.comparisonLinear m p r l e).le_opNorm _

theorem comparisonChart_fiber_increment (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0) (w : ℝ × ℂ) (z : ℂ) :
    (F.comparisonChart m p r l e rn ln en).symm (w+(0,z))-
      (F.comparisonChart m p r l e rn ln en).symm w =
      F.comparisonFiber m p l e z := by
  rw [F.comparisonChart_symm_apply,F.comparisonChart_symm_apply,F.comparisonFiber_apply]
  rw [add_sub_add_right_eq_sub,←map_sub]
  apply congrArg F.coordinatesEquiv.symm
  ext i
  fin_cases i <;> simp [Pi.sub_apply,Complex.add_re,Complex.add_im] <;> ring

noncomputable def physicalCollarShift (m p r l e : ℝ) (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) (ρ : ℝ) (Q : ℂ) (X : Space) : Space :=
  F.comparisonFiber m p l e
    ((χ (F.comparisonChart m p r l e rn ln en X).1*
      diskCutoff ρ (F.comparisonChart m p r l e rn ln en X).2) • Q)

theorem physicalCollarShift_lipschitz (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) (cutoff : ∀ z, χ z∈Icc (0:ℝ) 1)
    {B : ℝ≥0} (lip : LipschitzWith B χ) {ρ : ℝ} (positive : 0<ρ) (Q : ℂ) :
    LipschitzWith
      (‖F.comparisonFiber m p l e‖₊*
        (((B+(Real.toNNReal ρ)⁻¹)*‖Q‖₊)*‖F.comparisonLinear m p r l e‖₊))
      (F.physicalCollarShift m p r l e rn ln en χ ρ Q) := by
  have fiber : LipschitzWith ((B+(Real.toNNReal ρ)⁻¹)*‖Q‖₊)
      (fun x : ℝ × ℂ => (boundaryCollarShift χ ρ Q x).2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (show dist (boundaryCollarShift χ ρ Q x).2 (boundaryCollarShift χ ρ Q y).2 ≤
        dist (boundaryCollarShift χ ρ Q x) (boundaryCollarShift χ ρ Q y) by
      rw [Prod.dist_eq]; exact le_max_right _ _).trans
        ((boundaryCollarShift_lipschitz χ cutoff lip positive Q).dist_le_mul x y)
  exact (F.comparisonFiber m p l e).lipschitz.comp
    (fiber.comp (F.comparisonChart_lipschitz m p r l e rn ln en))

theorem physicalCollarShift_bound (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) (cutoff : ∀ z, χ z∈Icc (0:ℝ) 1)
    {ρ : ℝ} (positive : 0<ρ) (Q : ℂ) (X : Space) :
    ‖F.physicalCollarShift m p r l e rn ln en χ ρ Q X‖ ≤
      ‖F.comparisonFiber m p l e‖*‖Q‖ := by
  let w := F.comparisonChart m p r l e rn ln en X
  have scalar : χ w.1*diskCutoff ρ w.2∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (cutoff w.1).1 (diskCutoff_bounds positive w.2).1,
      mul_le_one₀ (cutoff w.1).2 (diskCutoff_bounds positive w.2).1
        (diskCutoff_bounds positive w.2).2⟩
  calc
    _ ≤ ‖F.comparisonFiber m p l e‖*‖(χ w.1*diskCutoff ρ w.2) • Q‖ :=
      (F.comparisonFiber m p l e).le_opNorm _
    _ ≤ ‖F.comparisonFiber m p l e‖*‖Q‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg scalar.1]
      exact mul_le_of_le_one_left (norm_nonneg Q) scalar.2

theorem physicalCollarShift_eq_zero (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) (ρ : ℝ) (Q : ℂ) (X : Space)
    (outside : χ (F.comparisonChart m p r l e rn ln en X).1=0 ∨
      ρ≤‖(F.comparisonChart m p r l e rn ln en X).2‖) :
    F.physicalCollarShift m p r l e rn ln en χ ρ Q X=0 := by
  rcases outside with zero | radius
  · simp [physicalCollarShift,zero]
  · have zero : diskCutoff ρ (F.comparisonChart m p r l e rn ln en X).2=0 := by
      rw [diskCutoff,max_eq_right (sub_nonpos.mpr radius)]
      simp
    simp [physicalCollarShift,zero]

theorem physicalCollarShift_chart_formula (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) (ρ : ℝ) (Q : ℂ) (X : Space) (t : ℝ) :
    X+t • F.physicalCollarShift m p r l e rn ln en χ ρ Q X =
      (F.comparisonChart m p r l e rn ln en).symm
        ((F.comparisonChart m p r l e rn ln en X).1,
          (F.comparisonChart m p r l e rn ln en X).2+
            t • ((χ (F.comparisonChart m p r l e rn ln en X).1*
              diskCutoff ρ (F.comparisonChart m p r l e rn ln en X).2) • Q)) := by
  let w := F.comparisonChart m p r l e rn ln en X
  let z := (χ w.1*diskCutoff ρ w.2) • Q
  have formula := F.comparisonChart_fiber_increment m p r l e rn ln en w (t • z)
  rw [show (F.comparisonChart m p r l e rn ln en).symm w=X from
    (F.comparisonChart m p r l e rn ln en).symm_apply_apply X,map_smul] at formula
  change (F.comparisonChart m p r l e rn ln en).symm (w.1+0,w.2+t • z)-X=
    t • F.physicalCollarShift m p r l e rn ln en χ ρ Q X at formula
  rw [add_zero] at formula
  rw [←formula]
  abel

noncomputable def physicalCollarLipschitz (m p r l e : ℝ) (B : ℝ≥0) (ρ : ℝ) (Q : ℂ) : ℝ≥0 :=
  ‖F.comparisonFiber m p l e‖₊*
    (((B+(Real.toNNReal ρ)⁻¹)*‖Q‖₊)*‖F.comparisonLinear m p r l e‖₊)

theorem physicalCollarShift_marked (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) {ρ : ℝ} (positive : 0<ρ) (Q : ℂ)
    {z : ℝ} (mark : χ z=1) (t : ℝ) :
    (F.comparisonChart m p r l e rn ln en).symm (z,0)+
        t • F.physicalCollarShift m p r l e rn ln en χ ρ Q
          ((F.comparisonChart m p r l e rn ln en).symm (z,0)) =
      (F.comparisonChart m p r l e rn ln en).symm (z,t • Q) := by
  rw [F.physicalCollarShift_chart_formula,Homeomorph.apply_symm_apply]
  simp [diskCutoff,mark,max_eq_left positive.le,positive.ne']

theorem physicalCollarShift_fixed_mark (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0)
    (χ : C(ℝ,ℝ)) (ρ : ℝ) (Q : ℂ) (z : ℝ) (P : ℂ)
    (outside : ρ≤‖P‖) :
    F.physicalCollarShift m p r l e rn ln en χ ρ Q
      ((F.comparisonChart m p r l e rn ln en).symm (z,P))=0 := by
  apply F.physicalCollarShift_eq_zero
  right
  simpa only [Homeomorph.apply_symm_apply] using! outside

theorem eventually_small_physical_collars {ι W : Type*} [Fintype ι]
    [TopologicalSpace W] (m p r l e : ι → ℝ) (B : ι → ℝ≥0) (ρ : ι → ℝ)
    (Q : W → ι → ℂ) {w₀ : W}
    (cont : ∀ i, ContinuousAt (fun w => Q w i) w₀) (zero : ∀ i, Q w₀ i=0)
    {b : ℝ≥0} (bp : 0<b) {η : ℝ} (positive : 0<η) :
    ∀ᶠ w in 𝓝 w₀,
      (∑ i, F.physicalCollarLipschitz (m i) (p i) (r i) (l i) (e i)
        (B i) (ρ i) (Q w i))<b ∧
      (∑ i, ‖F.comparisonFiber (m i) (p i) (l i) (e i)‖*‖Q w i‖)<η := by
  classical
  have lc : ContinuousAt (fun w => ∑ i,
      F.physicalCollarLipschitz (m i) (p i) (r i) (l i) (e i) (B i) (ρ i) (Q w i)) w₀ := by
    dsimp [physicalCollarLipschitz]
    fun_prop
  have uc : ContinuousAt (fun w => ∑ i,
      ‖F.comparisonFiber (m i) (p i) (l i) (e i)‖*‖Q w i‖) w₀ := by
    fun_prop
  have lzero : (∑ i, F.physicalCollarLipschitz (m i) (p i) (r i) (l i) (e i)
      (B i) (ρ i) (Q w₀ i))<b := by
    simpa [physicalCollarLipschitz,zero] using! bp
  have uzero : (∑ i, ‖F.comparisonFiber (m i) (p i) (l i) (e i)‖*‖Q w₀ i‖)<η := by
    simpa [zero] using! positive
  exact (lc.eventually (Iio_mem_nhds lzero)).and (uc.eventually (Iio_mem_nhds uzero))

theorem finite_physical_boundary_collars {ι : Type*} [Fintype ι]
    (m p r l e : ι → ℝ) (rn : ∀ i, r i≠0) (ln : ∀ i, l i≠0) (en : ∀ i, e i≠0)
    (χ : ι → C(ℝ,ℝ)) (cutoff : ∀ i z, χ i z∈Icc (0:ℝ) 1)
    (B : ι → ℝ≥0) (lip : ∀ i, LipschitzWith (B i) (χ i))
    (ρ : ι → ℝ) (positive : ∀ i, 0<ρ i) (Q : ι → ℂ)
    (A : ι → Set Space) (apart : Pairwise (fun i j => Disjoint (A i) (A j)))
    (supported : ∀ i X,
      χ i (F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).1≠0 →
      ‖(F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).2‖<ρ i →
      X∈A i)
    (small : (∑ i, F.physicalCollarLipschitz (m i) (p i) (r i) (l i) (e i)
      (B i) (ρ i) (Q i))<1) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ X, H 0 X=X) ∧
      (∀ i t X, X∈A i → H t X=
        (F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i)).symm
          ((F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).1,
            (F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).2+
              (t:ℝ) • ((χ i
                (F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).1*
                  diskCutoff (ρ i)
                    (F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).2) • Q i))) ∧
      (∀ t X, X∉⋃ i, A i → H t X=X) ∧
      (∀ t X, dist (H t X) X≤∑ i, ‖F.comparisonFiber (m i) (p i) (l i) (e i)‖*‖Q i‖) ∧
      LipschitzWith (∑ i, F.physicalCollarLipschitz (m i) (p i) (r i) (l i) (e i)
        (B i) (ρ i) (Q i)) (fun X => H 1 X-X) := by
  classical
  let D i := F.physicalCollarShift (m i) (p i) (r i) (l i) (e i)
    (rn i) (ln i) (en i) (χ i) (ρ i) (Q i)
  let c i := F.physicalCollarLipschitz (m i) (p i) (r i) (l i) (e i) (B i) (ρ i) (Q i)
  let u i := ‖F.comparisonFiber (m i) (p i) (l i) (e i)‖*‖Q i‖
  have zero (i : ι) (X : Space) (outside : X∉A i) : D i X=0 := by
    apply F.physicalCollarShift_eq_zero
    by_cases h : χ i
        (F.comparisonChart (m i) (p i) (r i) (l i) (e i) (rn i) (ln i) (en i) X).1=0
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt (fun hρ => outside (supported i X h hρ)))
  obtain ⟨H,forward,backward,start,formula,local_formula,fixed,bound,terminal⟩ :=
    finite_supported_displacement_motion A apart D c u
      (fun i => F.physicalCollarShift_lipschitz (m i) (p i) (r i) (l i) (e i)
        (rn i) (ln i) (en i) (χ i) (cutoff i) (lip i) (positive i) (Q i))
      (fun i X => F.physicalCollarShift_bound (m i) (p i) (r i) (l i) (e i)
        (rn i) (ln i) (en i) (χ i) (cutoff i) (positive i) (Q i) X)
      zero small
  refine ⟨H,forward,backward,start,?_,fixed,bound,terminal⟩
  intro i t X hX
  rw [local_formula i t X hX]
  exact F.physicalCollarShift_chart_formula (m i) (p i) (r i) (l i) (e i)
    (rn i) (ln i) (en i) (χ i) (ρ i) (Q i) X (t:ℝ)

end RulingFrame
end
end Trefoil.Nondevelopable
