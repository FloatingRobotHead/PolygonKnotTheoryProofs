import TrexagonCompat
import MovingFocusCrossingSigns

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

noncomputable def taperedLinearRegularization (q : C(Time,ℂ))
    (parameter taper : C(Time,ℝ)) (δ : ℝ) : C(Time,ℂ) :=
  ⟨fun v => q v + Complex.I * ((δ*taper v*parameter v : ℝ) : ℂ),by fun_prop⟩

theorem taperedLinearRegularization_zero (q : C(Time,ℂ)) (parameter taper : C(Time,ℝ)) :
    taperedLinearRegularization q parameter taper 0=q := by
  ext v
  simp [taperedLinearRegularization]

theorem taperedLinearRegularization_at_zero_taper (q : C(Time,ℂ))
    (parameter taper : C(Time,ℝ)) (δ : ℝ) {v : Time} (zero : taper v=0) :
    taperedLinearRegularization q parameter taper δ v=q v := by
  simp [taperedLinearRegularization,zero]

theorem taperedLinearRegularization_projection (p q : C(Time,ℂ))
    (parameter taper : C(Time,ℝ)) (δ : ℝ) (v : Time) :
    (taperedLinearRegularization q parameter taper δ v-p v).re=(q v-p v).re := by
  simp [taperedLinearRegularization,Complex.mul_re]

theorem taperedLinearRegularization_height (p q : C(Time,ℂ))
    (parameter taper : C(Time,ℝ)) (δ : ℝ) (v : Time) :
    (taperedLinearRegularization q parameter taper δ v-p v).im-(q v-p v).im=
      δ*taper v*parameter v := by
  simp [taperedLinearRegularization,Complex.mul_im]

theorem taperedLinearRegularization_uniform_inside
    (p q : C(Time,ℂ)) (parameter taper : C(Time,ℝ))
    (inside : ∀ v, ‖p v‖<1 ∧ ‖q v‖<1) :
    ∃ δ₀>0, ∀ δ ∈ Icc (0:ℝ) δ₀, ∀ v,
      max (max ‖p v‖ ‖q v‖)
        (max ‖p v‖ ‖taperedLinearRegularization q parameter taper δ v‖)<1 := by
  let m (v : Time) := max ‖p v‖ ‖q v‖
  have cm : Continuous m := p.continuous.norm.max q.continuous.norm
  obtain ⟨v₀,_,best⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Time).Nonempty) cm.continuousOn
  have mlt : m v₀<1 := max_lt (inside _).1 (inside _).2
  let amplitude (v : Time) := |taper v*parameter v|
  have ca : Continuous amplitude := (taper.continuous.mul parameter.continuous).abs
  obtain ⟨w₀,_,bound⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Time).Nonempty) ca.continuousOn
  let B := amplitude w₀
  have Bnon : 0≤B := abs_nonneg _
  let δ₀ := (1-m v₀)/(2*(B+1))
  have δpos : 0<δ₀ := div_pos (sub_pos.mpr mlt) (by positivity)
  have identity : δ₀*(B+1)=(1-m v₀)/2 := by
    dsimp [δ₀]
    field_simp <;> ring
  refine ⟨δ₀,δpos,?_⟩
  intro δ hδ v
  have correction : ‖Complex.I*((δ*taper v*parameter v : ℝ) : ℂ)‖≤δ*B := by
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [mul_assoc,abs_of_nonneg hδ.1,←abs_mul]
    exact mul_le_mul_of_nonneg_left (bound (mem_univ v)) hδ.1
  have qbound : ‖q v‖≤m v₀ := (le_max_right ..).trans (best (mem_univ v))
  have newbound : ‖taperedLinearRegularization q parameter taper δ v‖<1 := by
    change ‖q v+Complex.I*((δ*taper v*parameter v : ℝ) : ℂ)‖<1
    have estimate := (norm_add_le (q v) (Complex.I*((δ*taper v*parameter v : ℝ) : ℂ))).trans
      (add_le_add qbound correction)
    have scale := mul_le_mul_of_nonneg_right hδ.2 Bnon
    nlinarith
  exact max_lt (max_lt (inside v).1 (inside v).2) (max_lt (inside v).1 newbound)

theorem tapered_linear_regularization_relative
    (p q : C(Time,ℂ)) (parameter taper : C(Time,ℝ))
    (inside : ∀ v, ‖p v‖<1 ∧ ‖q v‖<1)
    (taper_nonneg : ∀ v, 0≤taper v) (taper_zero : taper 0=0) (taper_one : taper 1=0)
    (crossing_sign : ∀ v, (q v-p v).re=0 → 0<parameter v*(q v-p v).im) :
    ∃ δ₀>0, ∀ δ ∈ Icc (0:ℝ) δ₀,
      Tangle.Relative p q p (taperedLinearRegularization q parameter taper δ) {0,1} := by
  obtain ⟨δ₀,δpos,disk⟩ := taperedLinearRegularization_uniform_inside p q parameter taper inside
  refine ⟨δ₀,δpos,?_⟩
  intro δ hδ
  apply nonnegative_linear_regularization_relative p q p
    (taperedLinearRegularization q parameter taper δ) parameter taper hδ.1 taper_nonneg
    (disk δ hδ) ?_ (taperedLinearRegularization_projection p q parameter taper δ)
    crossing_sign (taperedLinearRegularization_height p q parameter taper δ)
  intro v hv
  refine ⟨rfl,?_⟩
  rcases mem_insert_iff.mp hv with hzero|hone
  · subst v
    exact (taperedLinearRegularization_at_zero_taper q parameter taper δ taper_zero).symm
  · have vone : v=1 := mem_singleton_iff.mp hone
    subst v
    exact (taperedLinearRegularization_at_zero_taper q parameter taper δ taper_one).symm

noncomputable def standardTaper : C(Time,ℝ) :=
  ⟨fun v => (v:ℝ)*(1-(v:ℝ)),by fun_prop⟩

theorem standardTaper_nonneg (v : Time) : 0≤standardTaper v :=
  mul_nonneg v.2.1 (sub_nonneg.mpr v.2.2)

@[simp] theorem standardTaper_zero : standardTaper 0=0 := by simp [standardTaper]
@[simp] theorem standardTaper_one : standardTaper 1=0 := by simp [standardTaper]

theorem standard_tapered_regularization_relative
    (p q : C(Time,ℂ)) (parameter : C(Time,ℝ))
    (inside : ∀ v, ‖p v‖<1 ∧ ‖q v‖<1)
    (crossing_sign : ∀ v, (q v-p v).re=0 → 0<parameter v*(q v-p v).im) :
    ∃ δ₀>0, ∀ δ ∈ Icc (0:ℝ) δ₀,
      Tangle.Relative p q p (taperedLinearRegularization q parameter standardTaper δ) {0,1} :=
  tapered_linear_regularization_relative p q parameter standardTaper inside
    standardTaper_nonneg standardTaper_zero standardTaper_one crossing_sign

noncomputable def plateauTaper (η : ℝ) : C(Time,ℝ) :=
  ⟨fun v => min 1 (min ((v:ℝ)/η) ((1-(v:ℝ))/η)),by fun_prop⟩

theorem plateauTaper_nonneg {η : ℝ} (positive : 0<η) (v : Time) :
    0≤plateauTaper η v :=
  le_min zero_le_one (le_min (div_nonneg v.2.1 positive.le)
    (div_nonneg (sub_nonneg.mpr v.2.2) positive.le))

theorem plateauTaper_le_one (η : ℝ) (v : Time) : plateauTaper η v≤1 := min_le_left ..

theorem plateauTaper_zero {η : ℝ} (positive : 0<η) : plateauTaper η 0=0 := by
  change min (1:ℝ) (min (0/η) ((1-0)/η))=0
  rw [zero_div,sub_zero,min_eq_left (one_div_nonneg.mpr positive.le),min_eq_right zero_le_one]

theorem plateauTaper_one {η : ℝ} (positive : 0<η) : plateauTaper η 1=0 := by
  change min (1:ℝ) (min (1/η) ((1-1)/η))=0
  rw [sub_self,zero_div,min_eq_right (one_div_nonneg.mpr positive.le),min_eq_right zero_le_one]

theorem plateauTaper_on_core {η : ℝ} (positive : 0<η) {v : Time}
    (core : (v:ℝ)∈Icc η (1-η)) : plateauTaper η v=1 := by
  apply min_eq_left
  apply le_min
  · exact (one_le_div positive).mpr core.1
  · exact (one_le_div positive).mpr (by change η ≤ 1 - (v:ℝ); linarith [core.2])

theorem plateauTaper_core_nonempty {η : ℝ} (positive : 0<η) (small : η<1/2) :
    ∃ v : Time, (v:ℝ)∈Icc η (1-η) ∧ plateauTaper η v=1 := by
  let v : Time := ⟨1/2,by constructor <;> norm_num⟩
  have core : (v:ℝ)∈Icc η (1-η) := by
    dsimp [v]
    constructor <;> linarith
  exact ⟨v,core,plateauTaper_on_core positive core⟩

theorem plateau_regularization_core_formula
    (p q : C(Time,ℂ)) (parameter : C(Time,ℝ)) {η : ℝ} (positive : 0<η)
    (δ : ℝ) {v : Time} (core : (v:ℝ)∈Icc η (1-η)) :
    taperedLinearRegularization q parameter (plateauTaper η) δ v=
      q v+Complex.I*((δ*parameter v : ℝ) : ℂ) ∧
    (taperedLinearRegularization q parameter (plateauTaper η) δ v-p v).im-
      (q v-p v).im=δ*parameter v := by
  constructor
  · simp [taperedLinearRegularization,plateauTaper_on_core positive core]
  · rw [taperedLinearRegularization_height,plateauTaper_on_core positive core,mul_one]

theorem plateau_tapered_regularization_relative
    (p q : C(Time,ℂ)) (parameter : C(Time,ℝ)) {η : ℝ}
    (positive : 0<η) (small : η<1/2)
    (inside : ∀ v, ‖p v‖<1 ∧ ‖q v‖<1)
    (crossing_sign : ∀ v, (q v-p v).re=0 → 0<parameter v*(q v-p v).im) :
    (∃ v : Time, (v:ℝ)∈Icc η (1-η) ∧ plateauTaper η v=1) ∧
    ∃ δ₀>0, ∀ δ ∈ Icc (0:ℝ) δ₀,
      Tangle.Relative p q p (taperedLinearRegularization q parameter (plateauTaper η) δ) {0,1} ∧
      ∀ v : Time, (v:ℝ)∈Icc η (1-η) →
        (taperedLinearRegularization q parameter (plateauTaper η) δ v-p v).im-
          (q v-p v).im=δ*parameter v := by
  refine ⟨plateauTaper_core_nonempty positive small,?_⟩
  obtain ⟨δ₀,δpos,relative⟩ := tapered_linear_regularization_relative p q parameter
    (plateauTaper η) inside (plateauTaper_nonneg positive) (plateauTaper_zero positive)
    (plateauTaper_one positive) crossing_sign
  exact ⟨δ₀,δpos,fun δ hδ => ⟨relative δ hδ,
    fun v core => (plateau_regularization_core_formula p q parameter positive δ core).2⟩⟩

theorem focal_standard_regularization_relative
    {x y d z : ℝ → ℝ} {b D : ℝ}
    (hx : ContinuousAt x 0) (hd : ContinuousAt d 0) (xn : x 0≠0) (dn : d 0≠0)
    (hy : AnalyticAt ℝ y 0) (ord : hy.order=2) (hb : 0<b) (hD : 0≤D)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∃ r>0, ∀ p q : C(Time,ℂ), ∀ parameter lateral chordHeight : C(Time,ℝ),
      (∀ v, ‖p v‖<1 ∧ ‖q v‖<1) →
      (∀ v, |parameter v|<r ∧ |lateral v|<r) →
      (∀ v, |chordHeight v|≤D*(lateral v)^2) →
      (∀ v, (q v-p v).re=0 → parameter v≠0) →
      (∀ v, (q v-p v).re=0 → x (parameter v)*lateral v=d (lateral v)*y (parameter v)) →
      (∀ v, (q v-p v).re=0 → (q v-p v).im=z (parameter v)-chordHeight v) →
      ∃ δ₀>0, ∀ δ ∈ Icc (0:ℝ) δ₀,
        Tangle.Relative p q p (taperedLinearRegularization q parameter standardTaper δ) {0,1} := by
  obtain ⟨r,rpos,sign⟩ := uniform_focal_crossing_rectangle hx hd xn dn hy ord hb hD jet
  refine ⟨r,rpos,?_⟩
  intro p q parameter lateral chordHeight inside near heightBound nonzero projected heightFormula
  apply standard_tapered_regularization_relative p q parameter inside
  intro v coincides
  have h := (sign (parameter v) (lateral v) (chordHeight v) 0
    (near v).1 (near v).2 (nonzero v coincides) (projected v coincides)
    (heightBound v) le_rfl).1
  rw [heightFormula v coincides]
  simpa using! h

end Trefoil.MovingFocus
