import TrexagonCompat
import RegularGraphParameters

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology

noncomputable section

structure LateralGraphBox (K : AnalyticKnot) (i : ℝ) where
  l : ℝ
  r : ℝ
  shear : ℝ
  L : ℝ
  R : ℝ
  before : l < i
  after : i < r
  lower : 0 < L
  upper : R < 1
  gap : L < R
  source : Time ≃ₜ Icc l r
  source_start : (source 0).val = l
  source_stop : (source 1).val = r
  longitudinal : ∀ z : Time,
    K.curve (source z) 0+shear*K.curve (source z) 1=L+(R-L)*z.val
  slope : deriv (fun s => K.curve s 0+shear*K.curve s 1) i=1
  forward : ∀ s ∈ Icc l r, 1/2 < deriv (fun u => K.curve u 0+shear*K.curve u 1) s
  normal_small : ∀ z : Time,
    ‖(⟨K.curve (source z) 1,K.curve (source z) 2⟩ : ℂ)‖ < 1
  transverse : ∀ z : Time, (source z).val ≠ i → K.curve (source z) 1 ≠ 0

theorem LateralHit.actual_graph_box {K : AnalyticKnot} {i x p ε : ℝ}
    (G : LateralHit K i x p) (hx : x ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ B : LateralGraphBox K i, i-ε < B.l ∧ B.r < i+ε := by
  obtain ⟨shear,l,r,cl,li,ir,cr,mono,inside,small,nz,slope,forward⟩ := G.longitudinal_window hx hε
  let f (s : ℝ) := K.curve s 0+shear*K.curve s 1
  have lr : l < r := li.trans ir
  have left : l ∈ Icc l r := left_mem_Icc.mpr lr.le
  have right : r ∈ Icc l r := right_mem_Icc.mpr lr.le
  have cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (K.coordAt 0 s).continuousAt.add (continuousAt_const.mul (K.coordAt 1 s).continuousAt)
  obtain ⟨parameter,start,stop,coord⟩ :=
    monotone_interval_parameterization f lr cont.continuousOn mono
  refine ⟨{
    l := l
    r := r
    shear := shear
    L := f l
    R := f r
    before := li
    after := ir
    lower := (inside l left).1
    upper := (inside r right).2
    gap := mono left right lr
    source := parameter
    source_start := start
    source_stop := stop
    longitudinal := coord
    slope := slope
    forward := forward
    normal_small := fun z => small (parameter z) (parameter z).property
    transverse := fun z ne => nz (parameter z) (parameter z).property ne },cl,cr⟩

namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

def chart (B : LateralGraphBox K i) : Space ≃ₜ ℝ × ℂ :=
  sourceSlabChart B.shear B.L B.R B.gap

def sourceGraph (B : LateralGraphBox K i) : C(Time,ℂ) :=
  ⟨fun z => ⟨K.curve (B.source z) 1,K.curve (B.source z) 2⟩,by
    change Continuous (Complex.equivRealProdCLM.symm ∘ (fun z : Time =>
      (K.curve (B.source z) 1,K.curve (B.source z) 2)))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    apply Continuous.prodMk
    · exact (continuous_iff_continuousAt.mpr (fun s => (K.coordAt 1 s).continuousAt)).comp
        (continuous_subtype_val.comp B.source.continuous)
    · exact (continuous_iff_continuousAt.mpr (fun s => (K.coordAt 2 s).continuousAt)).comp
        (continuous_subtype_val.comp B.source.continuous)⟩

theorem source_exact (B : LateralGraphBox K i) (z : Time) :
    B.chart (K.curve (B.source z)) = (z.val,B.sourceGraph z) := by
  apply Prod.ext
  · change (K.curve (B.source z) 0+B.shear*K.curve (B.source z) 1-B.L)/(B.R-B.L)=z.val
    rw [B.longitudinal]
    field_simp [(sub_pos.mpr B.gap).ne'] <;> ring
  · rfl

theorem source_image (B : LateralGraphBox K i) :
    RegularResolution.graphStrand B.chart.symm B.sourceGraph = K.curve '' Icc B.l B.r := by
  have point (z : Time) : B.chart.symm (z.val,B.sourceGraph z)=K.curve (B.source z) := by
    apply B.chart.injective
    rw [Homeomorph.apply_symm_apply,B.source_exact]
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨B.source z,(B.source z).property,(point z).symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨z,hz⟩ := B.source.surjective ⟨s,hs⟩
    refine ⟨z,?_⟩
    dsimp only
    rw [point,hz]

theorem source_endpoints (B : LateralGraphBox K i) :
    B.chart.symm (0,B.sourceGraph 0)=K.curve B.l ∧
    B.chart.symm (1,B.sourceGraph 1)=K.curve B.r := by
  have point (z : Time) : B.chart.symm (z.val,B.sourceGraph z)=K.curve (B.source z) := by
    apply B.chart.injective
    rw [Homeomorph.apply_symm_apply,B.source_exact]
  exact ⟨(point 0).trans (congrArg K.curve B.source_start),
    (point 1).trans (congrArg K.curve B.source_stop)⟩

theorem source_ends_nonzero (B : LateralGraphBox K i) :
    B.sourceGraph 0 ≠ 0 ∧ B.sourceGraph 1 ≠ 0 := by
  constructor
  · intro h
    exact B.transverse 0 (by rw [B.source_start]; exact B.before.ne)
      (congrArg Complex.re h)
  · intro h
    exact B.transverse 1 (by rw [B.source_stop]; exact B.after.ne')
      (congrArg Complex.re h)

def front (B : LateralGraphBox K i) (s : ℝ) : ℝ := K.curve s 0+B.shear*K.curve s 1

theorem continuous_front (B : LateralGraphBox K i) : Continuous B.front := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (K.coordAt 0 s).continuousAt.add (continuousAt_const.mul (K.coordAt 1 s).continuousAt)

def observation (B : LateralGraphBox K i) : Space →L[ℝ] ℝ :=
  EuclideanSpace.proj 0+B.shear • EuclideanSpace.proj 1

theorem observation_slope (B : LateralGraphBox K i) :
    B.observation (deriv K.curve i)=1 := by
  have d : HasDerivAt B.front (B.observation (deriv K.curve i)) i :=
    B.observation.hasFDerivAt.comp_hasDerivAt i
      (K.analytic i trivial).differentiableAt.hasDerivAt
  exact d.deriv.symm.trans B.slope

def returnFraction (B : LateralGraphBox K i) : C(ℝ × Time,ℝ) :=
  ⟨fun v => (B.L+(B.R-B.L)*v.2.val)/max (B.front v.1) (1/2),by
    apply Continuous.div (by fun_prop)
      ((B.continuous_front.comp continuous_fst).max continuous_const)
    intro v
    exact ((by norm_num : (0:ℝ)<1/2).trans_le (le_max_right ..)).ne'⟩

def returnGraph (B : LateralGraphBox K i) : C(ℝ × Time,ℂ) :=
  ⟨fun v => B.returnFraction v • (⟨K.curve v.1 1,K.curve v.1 2⟩ : ℂ),by
    apply B.returnFraction.continuous.smul
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun v : ℝ × Time => (K.curve v.1 1,K.curve v.1 2)))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    exact ((continuous_iff_continuousAt.mpr (fun s => (K.coordAt 1 s).continuousAt)).comp continuous_fst).prodMk
      ((continuous_iff_continuousAt.mpr (fun s => (K.coordAt 2 s).continuousAt)).comp continuous_fst)⟩

theorem return_exact {a t p : ℝ} (B : LateralGraphBox K i)
    (anchor : K.curve a=0) (terminal : LateralHit K t 1 p) :
    ∀ᶠ s in 𝓝 t, ∀ z : Time,
      B.returnFraction (s,z) ∈ Ioo (0:ℝ) 1 ∧
      B.chart (edge (K.curve a) (K.curve s) (B.returnFraction (s,z))) =
        (z.val,B.returnGraph (s,z)) ∧ ‖B.returnGraph (s,z)‖ < 1 := by
  have at0 := terminal.germ.self_of_nhds
  have y0 : K.curve t 1=0 := by simpa using! at0.1
  have z0 : K.curve t 2=0 := by simpa using! at0.2
  have ft : B.front t=1 := by simp [front,terminal.level,y0]
  have normalc : ContinuousAt (fun s => ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖) t := by
    apply ContinuousAt.norm
    change ContinuousAt (Complex.equivRealProdCLM.symm ∘
      (fun s => (K.curve s 1,K.curve s 2))) t
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((K.coordAt 1 t).continuousAt.prodMk (K.coordAt 2 t).continuousAt)
  have small : ∀ᶠ s in 𝓝 t, ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < 1 :=
    normalc.eventually_lt_const (by dsimp only; rw [y0,z0]; change ‖(0:ℂ)‖ < 1; simp)
  filter_upwards [small,continuousAt_const.eventually_lt B.continuous_front.continuousAt
    (show max B.R (1/2) < B.front t by rw [ft]; exact max_lt B.upper (by norm_num))]
    with s small frontLarge
  intro z
  have denominator : max (B.front s) (1/2)=B.front s :=
    max_eq_left ((le_max_right ..).trans frontLarge.le)
  have positive : 0 < B.front s := B.lower.trans (B.gap.trans ((le_max_left ..).trans_lt frontLarge))
  have value : B.returnFraction (s,z)=(B.L+(B.R-B.L)*z.val)/B.front s := by
    simp only [returnFraction,ContinuousMap.coe_mk,denominator]
  have numerator : B.L+(B.R-B.L)*z.val ∈ Icc B.L B.R := by
    constructor
    · nlinarith [z.property.1,B.gap]
    · nlinarith [z.property.2,B.gap]
  have proper : B.returnFraction (s,z) ∈ Ioo (0:ℝ) 1 := by
    rw [value]
    exact ⟨div_pos (B.lower.trans_le numerator.1) positive,
      (div_lt_one positive).mpr (numerator.2.trans_lt ((le_max_left ..).trans_lt frontLarge))⟩
  have coordinates (j : Fin 3) :
      edge (K.curve a) (K.curve s) (B.returnFraction (s,z)) j=
        B.returnFraction (s,z)*K.curve s j := by
    simp [edge,anchor,PiLp.add_apply,PiLp.smul_apply]
  refine ⟨proper,?_,?_⟩
  · apply Prod.ext
    · change (_+B.shear*_-B.L)/(B.R-B.L)=z.val
      rw [coordinates,coordinates]
      rw [show B.returnFraction (s,z)*K.curve s 0+
        B.shear*(B.returnFraction (s,z)*K.curve s 1)=B.returnFraction (s,z)*B.front s by
          dsimp [front]; ring,value,div_mul_cancel₀ _ positive.ne']
      field_simp [(sub_pos.mpr B.gap).ne'] <;> ring
    · apply Complex.ext <;> simp [chart,sourceSlabChart,returnGraph,coordinates,Complex.smul_re,Complex.smul_im]
  · change ‖B.returnFraction (s,z) • (⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos proper.1]
    exact (mul_le_mul_of_nonneg_right proper.2.le (norm_nonneg _)).trans_lt
      (by simpa using! small)

theorem return_at_contact {t p : ℝ} (B : LateralGraphBox K i)
    (terminal : LateralHit K t 1 p) (z : Time) : B.returnGraph (t,z)=0 := by
  have at0 := terminal.germ.self_of_nhds
  have y0 : K.curve t 1=0 := by simpa using! at0.1
  have z0 : K.curve t 2=0 := by simpa using! at0.2
  change B.returnFraction (t,z) • (⟨K.curve t 1,K.curve t 2⟩ : ℂ)=0
  rw [y0,z0]
  exact smul_zero _

end LateralGraphBox
end
end Trefoil.Cone
