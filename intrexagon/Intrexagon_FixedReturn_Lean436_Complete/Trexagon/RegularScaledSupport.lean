import TrexagonCompat
import RegularActualContactMovie

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

theorem LateralHit.small_graph_neighborhood {K : AnalyticKnot} {i x p ρ : ℝ}
    (site : LateralHit K i x p) (hρ : 0 < ρ) :
    ∃ ε > (0:ℝ), ∀ B : LateralGraphBox K i,
      i-ε < B.l → B.r < i+ε → ∀ z : Time, ‖B.sourceGraph z‖ < ρ := by
  have at0 := site.germ.self_of_nhds
  have y0 : K.curve i 1=0 := by simpa using! at0.1
  have z0 : K.curve i 2=0 := by simpa using! at0.2
  have normalc : ContinuousAt (fun s => ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖) i := by
    apply ContinuousAt.norm
    change ContinuousAt (Complex.equivRealProdCLM.symm ∘
      (fun s => (K.curve s 1,K.curve s 2))) i
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((K.coordAt 1 i).continuousAt.prodMk (K.coordAt 2 i).continuousAt)
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp
    (normalc.eventually_lt_const (show ‖(⟨K.curve i 1,K.curve i 2⟩ : ℂ)‖ < ρ by
      rw [y0,z0]; change ‖(0:ℂ)‖ < ρ; simpa))
  refine ⟨ε,hε,?_⟩
  intro B left right z
  apply small
  rw [mem_ball,Real.dist_eq,abs_lt]
  have hs := (B.source z).property
  constructor <;> linarith [hs.1,hs.2]

def normalRescale (ρ : ℝ) (hρ : 0 < ρ) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun z := (z.1,ρ⁻¹ • z.2)
  invFun z := (z.1,ρ • z.2)
  left_inv z := by ext <;> simp [smul_smul,hρ.ne']
  right_inv z := by ext <;> simp [smul_smul,hρ.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

def scaledChart (B : LateralGraphBox K i) (ρ : ℝ) (hρ : 0 < ρ) : Space ≃ₜ ℝ × ℂ :=
  B.chart.trans (normalRescale ρ hρ)

def scaledSourceGraph (B : LateralGraphBox K i) (ρ : ℝ) : C(Time,ℂ) :=
  ρ⁻¹ • B.sourceGraph

def scaledReturnGraph (B : LateralGraphBox K i) (ρ : ℝ) : C(ℝ × Time,ℂ) :=
  ρ⁻¹ • B.returnGraph

theorem scaled_source_exact (B : LateralGraphBox K i) {ρ : ℝ} (hρ : 0 < ρ) (z : Time) :
    B.scaledChart ρ hρ (K.curve (B.source z))=(z.val,B.scaledSourceGraph ρ z) := by
  change normalRescale ρ hρ (B.chart (K.curve (B.source z)))=_
  rw [B.source_exact]
  rfl

theorem scaled_source_inside (B : LateralGraphBox K i) {ρ : ℝ} (hρ : 0 < ρ)
    (small : ∀ z, ‖B.sourceGraph z‖ < ρ) : ∀ z, ‖B.scaledSourceGraph ρ z‖ < 1 := by
  intro z
  change ‖ρ⁻¹ • B.sourceGraph z‖ < 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div]
  exact (div_lt_one hρ).mpr (small z)

theorem scaled_source_image (B : LateralGraphBox K i) {ρ : ℝ} (hρ : 0 < ρ) :
    RegularResolution.graphStrand (B.scaledChart ρ hρ).symm (B.scaledSourceGraph ρ)=
      K.curve '' Icc B.l B.r := by
  have point (z : Time) : (B.scaledChart ρ hρ).symm (z.val,B.scaledSourceGraph ρ z)=
      K.curve (B.source z) := by
    apply (B.scaledChart ρ hρ).injective
    rw [Homeomorph.apply_symm_apply,B.scaled_source_exact hρ]
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨B.source z,(B.source z).property,(point z).symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨z,hz⟩ := B.source.surjective ⟨s,hs⟩
    refine ⟨z,?_⟩
    dsimp only
    rw [point,hz]

theorem scaled_return_exact {a t p ρ : ℝ} (B : LateralGraphBox K i)
    (anchor : K.curve a=0) (terminal : LateralHit K t 1 p) (hρ : 0 < ρ) :
    ∀ᶠ s in 𝓝 t, ∀ z : Time,
      B.returnFraction (s,z) ∈ Ioo (0:ℝ) 1 ∧
      B.scaledChart ρ hρ (edge (K.curve a) (K.curve s) (B.returnFraction (s,z)))=
        (z.val,B.scaledReturnGraph ρ (s,z)) ∧ ‖B.scaledReturnGraph ρ (s,z)‖ < 1 := by
  filter_upwards [B.return_exact anchor terminal,B.return_uniform_small anchor terminal hρ]
    with s actual small
  intro z
  refine ⟨(actual z).1,?_,?_⟩
  · change normalRescale ρ hρ (B.chart (edge _ _ _))=_
    rw [(actual z).2.1]
    rfl
  · change ‖ρ⁻¹ • B.returnGraph (s,z)‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div]
    exact (div_lt_one hρ).mpr (small z)

theorem scaled_cylinder_exterior (B : LateralGraphBox K i) {ρ : ℝ} (hρ : 0 < ρ)
    (v : Space) :
    v ∈ RegularResolution.cylinderExterior (B.scaledChart ρ hρ).symm ↔
      (B.chart v).1 ≤ 0 ∨ 1 ≤ (B.chart v).1 ∨ ρ ≤ ‖(B.chart v).2‖ := by
  change (B.chart v).1 ≤ 0 ∨ 1 ≤ (B.chart v).1 ∨ ‖ρ⁻¹ • (B.chart v).2‖ ≥ 1 ↔ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div]
  have bound : (1:ℝ) ≤ ‖(B.chart v).2‖/ρ ↔ ρ ≤ ‖(B.chart v).2‖ := by
    simpa using! (le_div_iff₀ hρ : (1:ℝ) ≤ ‖(B.chart v).2‖/ρ ↔ 1*ρ ≤ ‖(B.chart v).2‖)
  exact or_congr Iff.rfl (or_congr Iff.rfl bound)

end LateralGraphBox
end
end Trefoil.Cone
