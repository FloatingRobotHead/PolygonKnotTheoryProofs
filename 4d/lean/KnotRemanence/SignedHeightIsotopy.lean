module
public import KnotRemanence.SmoothCrossingResolution

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Positive rescaling of each crossing's height difference suffices for
ambient equivalence, with arbitrary signs and arbitrary singular crossings. -/
theorem PlanarPairedCurve.signed_height_isotopy {J : Type*} [Finite J]
    (C : PlanarPairedCurve J) (hclosed : IsClosedMap C.curve)
    (h₀ h₁ : ℝ → ℝ) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁)
    (hscale : ∀ j, ∃ a : ℝ, 0 < a ∧
      h₁ (C.endpoints (j,false))-h₁ (C.endpoints (j,true)) =
        a*(h₀ (C.endpoints (j,false))-h₀ (C.endpoints (j,true)))) :
    ∃ F : AmbientIsotopy PullSpace,
      (∀ t, F.homeomorph 1 (pullPoint (C.curve t).1 (C.curve t).2 (h₀ t)) =
        pullPoint (C.curve t).1 (C.curve t).2 (h₁ t)) ∧
      ∀ (s : unitInterval) (t : ℝ), h₀ t = 0 → h₁ t = 0 →
        F.homeomorph s (pullPoint (C.curve t).1 (C.curve t).2 0) =
          pullPoint (C.curve t).1 (C.curve t).2 0 := by
  choose ratios hpos hratio using hscale
  let p (j : J) := C.curve (C.endpoints (j,false))
  obtain ⟨a,ha,hapos,haj⟩ := exists_positive_plane_extension p C.crossing_points_injective ratios hpos
  let f (t : ℝ) := h₁ t-a (C.curve t)*h₀ t
  have hf : Continuous f := hc₁.sub ((ha.comp C.continuous).mul hc₀)
  have hpair (j : J) : f (C.endpoints (j,false)) = f (C.endpoints (j,true)) := by
    unfold f
    rw [← C.paired j]
    have h := haj j
    change a (C.curve (C.endpoints (j,false))) = ratios j at h
    rw [h]
    linear_combination hratio j
  have he (x y : ℝ) (hxy : C.curve x = C.curve y) : f x = f y := by
    by_cases h : x = y
    · rw [h]
    · obtain ⟨j,b,hx,hy⟩ := C.complete x y h hxy
      rw [hx,hy]
      cases b
      · exact hpair j
      · exact (hpair j).symm
  obtain ⟨b,hb,hbf⟩ := continuous_plane_factor_of_closed C.continuous hclosed hf he
  refine ⟨verticalAffineIsotopy a b ha hb hapos,?_,?_⟩
  · intro t
    rw [verticalAffineIsotopy_end]
    funext i
    fin_cases i
    · rfl
    · rfl
    · change a (C.curve t)*h₀ t+b (C.curve t) = h₁ t
      rw [hbf]
      unfold f
      ring
  · intro s t h0 h1
    have hz : b (C.curve t) = 0 := by rw [hbf]; simp [f,h0,h1]
    funext i
    fin_cases i
    · rfl
    · rfl
    · change ((1-(s:ℝ))+(s:ℝ)*a (C.curve t))*0+(s:ℝ)*b (C.curve t) = 0
      simp [hz]

/-- Any continuous height lift is equivalent to the canonical smooth
height lift with the same signed crossing differences. -/
theorem PlanarPairedCurve.canonical_resolution_related {J : Type*} [Fintype J]
    (C : PlanarPairedCurve J) (hc : IsClosedMap C.curve)
    (h : ℝ → ℝ) (hh : Continuous h) :
    AmbientRelated (fun t => pullPoint (C.curve t).1 (C.curve t).2 (h t))
      (C.resolutionLift (fun j => (h (C.endpoints (j,false))-h (C.endpoints (j,true)))/2)) := by
  let a : J → ℝ := fun j => (h (C.endpoints (j,false))-h (C.endpoints (j,true)))/2
  let h₁ : ℝ → ℝ := fun t => C.resolutionLift a t 2
  have hc₁ : Continuous h₁ := (continuous_apply 2).comp (C.resolutionLift_continuous a)
  have hs (j : J) : ∃ r : ℝ, 0 < r ∧
      h₁ (C.endpoints (j,false))-h₁ (C.endpoints (j,true)) =
        r*(h (C.endpoints (j,false))-h (C.endpoints (j,true))) := by
    refine ⟨1,zero_lt_one,?_⟩
    dsimp [h₁]
    rw [C.resolutionLift_at,C.resolutionLift_at]
    simp only [Bool.false_eq_true,ite_false,ite_true,one_mul]
    dsimp [a]
    ring
  obtain ⟨F,hF,_⟩ := C.signed_height_isotopy hc h h₁ hh hc₁ hs
  exact ⟨F,hF⟩

end
end KnotRemanence
