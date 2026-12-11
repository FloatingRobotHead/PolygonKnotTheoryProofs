import TrexagonCompat
import AffineHexagonType
import CyclicSourceOrder

namespace Trefoil
open Set
noncomputable section

theorem AmbientIsotopic.conjugate {S T : Set Space} (h : AmbientIsotopic S T)
    (e : Space ≃ₜ Space) : AmbientIsotopic (e '' S) (e '' T) := by
  obtain ⟨H, cf, ci, start, stop⟩ := h
  let J (t : Time) := (e.symm.trans (H t)).trans e
  refine ⟨J, e.continuous.comp (cf.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))),
    e.continuous.comp (ci.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))), ?_, ?_⟩
  · intro x
    change e (H _ (e.symm x)) = x
    rw [start, e.apply_symm_apply]
  · rw [← stop, image_image, image_image]
    apply image_congr
    intro x _
    change e (H _ (e.symm (e x))) = e (H _ x)
    rw [e.symm_apply_apply]

theorem affine_formula (E : Space ≃ᵃ[ℝ] Space) (x : Space) :
    E x = E.linear x + E 0 := by
  simpa using! E.map_vadd' (0 : Space) x

noncomputable def affineKnot (K : AnalyticKnot) (E : Space ≃ᵃ[ℝ] Space) : AnalyticKnot where
  curve := E ∘ K.curve
  periodic t := congrArg E (K.periodic t)
  analytic := by
    intro t _
    have h := ((E.linear.toContinuousLinearEquiv.analyticAt _).comp
      (K.analytic t trivial)).add (analyticAt_const (v := E 0))
    convert! h using 1
    funext s
    exact affine_formula E (K.curve s)
  regular t := by
    have h := HasDerivAt.add_const (E 0)
      (E.linear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t (K.analytic t trivial).differentiableAt.hasDerivAt)
    have d : HasDerivAt (E ∘ K.curve) (E.linear (deriv K.curve t)) t := by
      convert! h using 1
      funext s
      exact affine_formula E (K.curve s)
    rw [d.deriv]
    exact fun e => K.regular t (E.linear.injective (e.trans (map_zero _).symm))
  embedded := fun _ ha _ hb e => K.embedded ha hb (E.injective e)

theorem polygonMap_affine (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    polygonMap (E ∘ v) = E ∘ polygonMap v := by
  funext q
  simp only [polygonMap, Function.comp_apply, edge]
  rw [affine_formula E (v q.1), affine_formula E (v (q.1+1)),
    affine_formula E ((1-(q.2 : ℝ)) • v q.1 + (q.2 : ℝ) • v (q.1+1))]
  simp only [map_add, map_smul]
  module

theorem affine_trefoil_polygon (E : Space ≃ᵃ[ℝ] Space) {v : Fin 6 → Space}
    (embedded : Function.Injective (polygonMap v)) {m : Bool}
    (type : AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)) :
    ∃ n, AmbientIsotopic (range (polygonMap (E ∘ v))) (torusTrefoil n) := by
  obtain ⟨n, imageType⟩ := AffineHexagon.affine_image_type E v embedded
  have reflected := type.conjugate (AffineHexagon.mirrorHomeomorph n)
  change AmbientIsotopic (AffineHexagon.mirrorPoint n '' range (polygonMap v))
    (AffineHexagon.mirrorPoint n '' torusTrefoil m) at reflected
  rw [AffineHexagon.mirror_torus] at reflected
  refine ⟨xor n m, ?_⟩
  rw [polygonMap_affine, range_comp]
  exact imageType.trans reflected

theorem hasTrefoilHexagon_affine_iff (K : AnalyticKnot) (E : Space ≃ᵃ[ℝ] Space) :
    HasTrefoilHexagon (affineKnot K E) ↔ HasTrefoilHexagon K := by
  have forward (J : AnalyticKnot) (F : Space ≃ᵃ[ℝ] Space)
      (h : HasTrefoilHexagon J) : HasTrefoilHexagon (affineKnot J F) := by
    obtain ⟨t, ordered, bounds, embedded, m, type⟩ := h
    have v : (affineKnot J F).curve ∘ t = F ∘ (J.curve ∘ t) := rfl
    refine ⟨t, ordered, bounds, ?_, ?_⟩
    · rw [v, polygonMap_affine]
      exact F.injective.comp embedded
    · rw [v]
      exact affine_trefoil_polygon F embedded type
  constructor
  · intro h
    have back := forward (affineKnot K E) E.symm h
    have same : affineKnot (affineKnot K E) E.symm = K := by
      cases K
      simp only [affineKnot, Function.comp_def, E.symm_apply_apply]
    exact same ▸ back
  · exact forward K E

end
end Trefoil
