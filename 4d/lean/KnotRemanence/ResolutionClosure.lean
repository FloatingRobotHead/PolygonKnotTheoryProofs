module
public import KnotRemanence.SmoothResolutionFamily
public import KnotRemanence.LongCutCompactIsotopy

@[expose] public section
namespace KnotRemanence
open Set Topology OnePoint
noncomputable section

def longClosureTrace (f : ℝ → PullSpace) : Set (OnePoint PullSpace) :=
  insert ∞ (((↑) : PullSpace → OnePoint PullSpace) '' range f)

/-- An ambient equivalence of long parametrizations extends to their
closed traces in the one-point compactification. -/
theorem ambientRelated_closure {f g : ℝ → PullSpace} (h : AmbientRelated f g) :
    ∃ H : AmbientIsotopy (OnePoint PullSpace),
      H.homeomorph 1 '' longClosureTrace f = longClosureTrace g := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H.onePoint,?_⟩
  unfold longClosureTrace
  rw [image_insert_eq]
  have hinf : H.onePoint.homeomorph 1 ∞ = ∞ := rfl
  rw [hinf,image_image]
  have he : (fun p : PullSpace => H.onePoint.homeomorph 1 (p : OnePoint PullSpace)) ∘ f =
      fun t => (g t : OnePoint PullSpace) := by
    funext t
    change (H.homeomorph 1 (f t) : OnePoint PullSpace) = _
    rw [hH]
  rw [← range_comp,he,range_comp']

/-- Equality of closed-knot invariants follows for each concrete resolution
whose height differences agree up to positive scale. -/
theorem PlanarPairedCurve.resolution_closure_value
    {J G : Type*} [Fintype J] (C : PlanarPairedCurve J) (hc : IsClosedMap C.curve)
    (v : Set (OnePoint PullSpace) → G)
    (hv : ∀ s t, (∃ H : AmbientIsotopy (OnePoint PullSpace), H.homeomorph 1 '' s = t) → v s = v t)
    (h₀ h₁ : ℝ → ℝ) (hh₀ : Continuous h₀) (hh₁ : Continuous h₁)
    (hscale : ∀ j, ∃ a : ℝ, 0 < a ∧
      h₁ (C.endpoints (j,false))-h₁ (C.endpoints (j,true)) =
        a*(h₀ (C.endpoints (j,false))-h₀ (C.endpoints (j,true)))) :
    v (longClosureTrace (fun t => pullPoint (C.curve t).1 (C.curve t).2 (h₀ t))) =
      v (longClosureTrace (fun t => pullPoint (C.curve t).1 (C.curve t).2 (h₁ t))) := by
  obtain ⟨H,hH,_⟩ := C.signed_height_isotopy hc h₀ h₁ hh₀ hh₁ hscale
  exact hv _ _ (ambientRelated_closure ⟨H,hH⟩)

/-- Alternating resolution values are unchanged on replacing every vertex
by its canonical smooth height lift. This applies to arbitrary cube dimension. -/
theorem PlanarPairedCurve.canonical_cube_value
    {J G : Type*} [Fintype J] [AddCommGroup G] (C : PlanarPairedCurve J)
    (hc : IsClosedMap C.curve) (n : ℕ) (height : Cube n → ℝ → ℝ)
    (hh : ∀ b, Continuous (height b)) (v : Set (OnePoint PullSpace) → G)
    (hv : ∀ s t, (∃ H : AmbientIsotopy (OnePoint PullSpace), H.homeomorph 1 '' s = t) → v s = v t) :
    altSum n (fun b => v (longClosureTrace
      (fun t => pullPoint (C.curve t).1 (C.curve t).2 (height b t)))) =
    altSum n (fun b => v (longClosureTrace (C.resolutionLift
      (fun j => (height b (C.endpoints (j,false))-height b (C.endpoints (j,true)))/2)))) := by
  congr 1
  funext b
  exact hv _ _ (ambientRelated_closure (C.canonical_resolution_related hc (height b) (hh b)))

/-- On a fixed closed planar projection, the signs and zero pattern of
the amplitudes completely determine the ambient class of the lift. -/
theorem PlanarPairedCurve.resolutionLift_same_sign
    {J : Type*} [Fintype J] (C : PlanarPairedCurve J) (hc : IsClosedMap C.curve)
    (a b : J → ℝ)
    (h : ∀ j, (a j = 0 ∧ b j = 0) ∨ 0 < a j*b j) :
    AmbientRelated (C.resolutionLift a) (C.resolutionLift b) := by
  have hs (j : J) : ∃ r : ℝ, 0 < r ∧
      C.resolutionLift b (C.endpoints (j,false)) 2 -
        C.resolutionLift b (C.endpoints (j,true)) 2 =
      r*(C.resolutionLift a (C.endpoints (j,false)) 2 -
        C.resolutionLift a (C.endpoints (j,true)) 2) := by
    rw [C.resolutionLift_gap,C.resolutionLift_gap]
    rcases h j with ⟨ha,hb⟩ | hp
    · exact ⟨1,zero_lt_one,by simp [ha,hb]⟩
    · have ha : a j ≠ 0 := by intro hz; simp [hz] at hp
      have hr : 0 < b j / a j := by
        rcases mul_pos_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact div_pos hb ha
        · exact div_pos_of_neg_of_neg hb ha
      refine ⟨b j / a j,hr,?_⟩
      field_simp
  obtain ⟨F,hF,_⟩ := C.signed_height_isotopy hc
    (fun t => C.resolutionLift a t 2) (fun t => C.resolutionLift b t 2)
    ((continuous_apply 2).comp (C.resolutionLift_continuous a))
    ((continuous_apply 2).comp (C.resolutionLift_continuous b)) hs
  exact ⟨F,hF⟩

end
end KnotRemanence
