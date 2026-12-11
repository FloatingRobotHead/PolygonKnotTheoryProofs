import TrexagonCompat
import Trefoil.B07PhysicalConclusion
import Trefoil.DiskCylinderChart
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
open private normMap norm_normMap normMap_inv normMap_cont from Trefoil.DiskCylinderChart

private theorem round_mem_iff (x : Space) : x∈roundCircle ↔ x 2=0 ∧ ‖x‖=1 := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨rfl,?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
  · rintro ⟨flat,unit⟩
    let z : ℂ := ⟨x 0,x 1⟩
    have sum := congrArg (fun a : ℝ => a^2) unit
    change ‖x‖^2=(1:ℝ)^2 at sum
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three] at sum
    simp only [Real.norm_eq_abs,sq_abs,flat,zero_pow,add_zero,one_pow,OfNat.ofNat_ne_zero] at sum
    have nz : ‖z‖=1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa [z,pow_two] using! sum
    refine ⟨z.arg,?_⟩
    ext i
    fin_cases i
    · exact (by simpa only [nz,one_mul] using! Complex.norm_mul_cos_arg z : Real.cos z.arg=z.re)
    · exact (by simpa only [nz,one_mul] using! Complex.norm_mul_sin_arg z : Real.sin z.arg=z.im)
    · exact flat.symm

theorem round_to_square : ∃ R : Space ≃ₜ (Fin 3 → ℝ),
    ∀ x, x∈roundCircle ↔ (R x) 2=0 ∧ ‖R x‖=1 := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let R : Space ≃ₜ (Fin 3 → ℝ) :=
    { toFun := normMap E, invFun := normMap E.symm, left_inv := normMap_inv E,
      right_inv := normMap_inv E.symm, continuous_toFun := normMap_cont E, continuous_invFun := normMap_cont E.symm }
  refine ⟨R,fun x => ?_⟩
  have plane : (R x) 2=0 ↔ x 2=0 := by
    by_cases eq : x=0
    · subst x; simp [R,normMap]
    · change (‖x‖ / ‖E x‖) * x 2=0 ↔ _
      have ne := div_ne_zero (norm_ne_zero_iff.mpr eq) (norm_ne_zero_iff.mpr ((map_ne_zero_iff E E.injective).mpr eq))
      simp only [mul_eq_zero,ne,false_or]
  exact (round_mem_iff x).trans (and_congr plane.symm (by rw [show ‖R x‖=‖x‖ from norm_normMap E x]))

noncomputable def PolyhedralBandCharts (K : Set AmbientThreeSphere) (b : Time × Time → AmbientThreeSphere) : Prop :=
  (∃ (P : (ℝ × ℂ) → AmbientThreeSphere) (U : Set (ℝ × ℂ)),
    IsOpenEmbedding P ∧ IsOpen U ∧ (∀ q, coord q∈U ∧ P (coord q)=b q) ∧
    ∀ p∈U, (P p∈range b ↔ p∈range coord) ∧ (P p∈K ↔ p.2=0 ∨ p.2=1)) ∧
  ∃ (Q : (Fin 3 → ℝ) → AmbientThreeSphere) (V : Set (Fin 3 → ℝ)),
    IsOpenEmbedding Q ∧ IsOpen V ∧ K \ range b⊆Q '' V ∧
    ∀ y∈V, Q y∉range b ∧ (Q y∈K ↔ y 2=0 ∧ ‖y‖=1)

theorem polyhedral_band_charts {o : AmbientThreeSphere} {K : Set AmbientThreeSphere}
    {b : Time × Time → AmbientThreeSphere} {a : Bool → AddCircle (3:ℝ) → AmbientThreeSphere} {i : Bool}
    (std : SphericalBandPresentation o K b a i) : PolyhedralBandCharts K b := by
  obtain ⟨P,U,ep,op,rect,near⟩ := std.collar
  constructor
  · refine ⟨P,U,ep,op,rect,fun p hp => ⟨?_,near p hp⟩⟩
    constructor
    · rintro ⟨q,eq⟩
      exact ⟨q,ep.injective ((rect q).2.trans eq)⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q,(rect q).2.symm⟩
  · obtain ⟨H,round⟩ := std.unknot
    obtain ⟨R,polygon⟩ := round_to_square
    let j := finitePoint o
    let Q := H.symm ∘ j ∘ R.symm
    have ej := finitePoint_openEmbedding o
    have eq : IsOpenEmbedding Q := H.symm.isOpenEmbedding.comp (ej.comp R.symm.isOpenEmbedding)
    let V := Q ⁻¹' (range b)ᶜ
    have opV := (isCompact_range std.band.continuous).isClosed.isOpen_compl.preimage eq.continuous
    refine ⟨Q,V,eq,opV,?_,fun y hy => ⟨hy,?_⟩⟩
    · intro k hk
      have on : H k∈j '' roundCircle := round ▸ mem_image_of_mem H hk.1
      obtain ⟨x,_,same⟩ := on
      have hit : Q (R x)=k := by
        change H.symm (j (R.symm (R x)))=k
        rw [R.symm_apply_apply,same,H.symm_apply_apply]
      exact ⟨R x,show Q (R x)∉range b from hit.symm ▸ hk.2,hit⟩
    · have imageEq : H (Q y)=j (R.symm y) := H.apply_symm_apply _
      have inside : Q y∈K ↔ R.symm y∈roundCircle := by
        calc Q y∈K ↔ H (Q y)∈H '' K := H.injective.mem_set_image.symm
             _ ↔ j (R.symm y)∈j '' roundCircle := by rw [round,imageEq]
             _ ↔ R.symm y∈roundCircle := ej.injective.mem_set_image
      exact inside.trans (by simpa only [R.apply_symm_apply] using! polygon (R.symm y))

noncomputable def PolyhedralTrivialBand : Prop :=
  ∀ (o : AmbientThreeSphere) (K : Set AmbientThreeSphere)
    (b : Time × Time → AmbientThreeSphere) (a : Bool → AddCircle (3:ℝ) → AmbientThreeSphere)
    (i : Bool), SphericalBandPresentation o K b a i → PolyhedralBandCharts K b →
    ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (r : ℝ), 0<r ∧
      MapsTo H (range (a i)) (finitePoint o '' ball 0 r) ∧
      MapsTo H (range (a (!i))) (finitePoint o '' closedBall 0 r)ᶜ ∧
      ProperArcIntersection b (H ⁻¹' (finitePoint o '' sphere 0 r))

theorem spherical_trivial_band_iff_polyhedral : SphericalTrivialBand ↔ PolyhedralTrivialBand :=
  ⟨fun h o K b a i std _ => h o K b a i std,fun h o K b a i std => h o K b a i std (polyhedral_band_charts std)⟩

theorem manuscript_of_polyhedral_trivial_band (h : PolyhedralTrivialBand) : Manuscript.ManuscriptClaim :=
  manuscript_of_spherical_trivial_band (spherical_trivial_band_iff_polyhedral.mpr h)

end
end TrexagonTransfer
