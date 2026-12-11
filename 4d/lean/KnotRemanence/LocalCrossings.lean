module

public import KnotRemanence.AnalyticEvents
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.Filter.Finite

/-! Local transverse crossing certificates. Nonzero derivatives are hypotheses
here: existence of a global path avoiding critical and simultaneous walls is
still a separate theorem to prove. -/

@[expose] public section
namespace KnotRemanence
open Filter Set
open scoped Topology

theorem positive_derivative_crossing {f : ℝ → ℝ} {x a : ℝ}
    (hd : HasDerivAt f a x) (ha : 0 < a) (hz : f x = 0) :
    ∀ᶠ t in 𝓝 x, (x < t → 0 < f t) ∧ (t < x → f t < 0) ∧ (f t = 0 ↔ t = x) := by
  have hs : ∀ᶠ t in 𝓝[≠] x, 0 < slope f x t :=
    hd.tendsto_slope.eventually (eventually_gt_nhds ha)
  rw [eventually_nhdsWithin_iff] at hs
  filter_upwards [hs] with t ht
  by_cases he : t = x
  · subst t
    simp [hz]
  · have hpos := ht he
    rw [slope_def_field, hz, sub_zero] at hpos
    have hft : f t ≠ 0 := by intro h; simp [h] at hpos
    refine ⟨?_, ?_, by simp [hft, he]⟩
    · intro htx
      exact (div_pos_iff.mp hpos).resolve_right (by intro h; linarith [h.2]) |>.1
    · intro htx
      exact (div_pos_iff.mp hpos).resolve_left (by intro h; linarith [h.2]) |>.1

/-- Any nonzero scalar derivative gives opposite signed resolutions and a
unique zero in a neighborhood, including the case of negative derivative. -/
theorem nonzero_derivative_crossing {f : ℝ → ℝ} {x a : ℝ}
    (hd : HasDerivAt f a x) (ha : a ≠ 0) (hz : f x = 0) :
    ∀ᶠ t in 𝓝 x, (x < t → 0 < a * f t) ∧ (t < x → a * f t < 0) ∧
      (f t = 0 ↔ t = x) := by
  have hg := positive_derivative_crossing (hd.const_mul a)
    (mul_self_pos.mpr ha) (by simp [hz])
  simpa [ha] using hg

/-- Every other member of a finite continuous wall family stays nonzero near
an event at which only the marked wall vanishes. -/
theorem other_walls_stay_nonzero {W : Type*} [Finite W]
    (F : W → ℝ → ℝ) (marked : W) (x : ℝ)
    (hc : ∀ w, ContinuousAt (F w) x)
    (hu : ∀ w, w ≠ marked → F w x ≠ 0) :
    ∀ᶠ t in 𝓝 x, ∀ w, w ≠ marked → F w t ≠ 0 := by
  apply eventually_all.mpr
  intro w
  by_cases hw : w = marked
  · exact Eventually.of_forall (by simp [hw])
  · exact ((hc w).eventually_ne (hu w hw)).mono (fun _ ht _ => ht)

theorem isolated_transverse_wall {W : Type*} [Finite W]
    (F : W → ℝ → ℝ) (marked : W) (x a : ℝ)
    (hc : ∀ w, ContinuousAt (F w) x)
    (hu : ∀ w, w ≠ marked → F w x ≠ 0)
    (hz : F marked x = 0) (hd : HasDerivAt (F marked) a x) (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝 x,
      (∀ w, F w t = 0 ↔ w = marked ∧ t = x) ∧
      (x < t → 0 < a * F marked t) ∧ (t < x → a * F marked t < 0) := by
  filter_upwards [other_walls_stay_nonzero F marked x hc hu,
    nonzero_derivative_crossing hd ha hz] with t ho hs
  refine ⟨?_, hs.1, hs.2.1⟩
  intro w
  by_cases hw : w = marked
  · simpa [hw] using hs.2.2
  · simp [ho w hw, hw]

def planeVelocity (velocity normal : Fin 3 → ℝ) : ℝ :=
  normal 0 * velocity 0 + normal 1 * velocity 1 + normal 2 * velocity 2

theorem planeEquation_derivative (γ : ℝ → Fin 3 → ℝ) (velocity normal : Fin 3 → ℝ)
    (offset x : ℝ) (hd : ∀ i, HasDerivAt (fun t => γ t i) (velocity i) x) :
    HasDerivAt (planeEquation γ normal offset) (planeVelocity velocity normal) x := by
  exact ((((hd 0).const_mul (normal 0)).add ((hd 1).const_mul (normal 1))).add
      ((hd 2).const_mul (normal 2))).sub_const offset

/-- A source point moving through a plane with nonzero normal velocity crosses
it once locally, with opposite signed sides. -/
theorem source_plane_transverse_crossing (γ : ℝ → Fin 3 → ℝ)
    (velocity normal : Fin 3 → ℝ) (offset x : ℝ)
    (hd : ∀ i, HasDerivAt (fun t => γ t i) (velocity i) x)
    (hz : planeEquation γ normal offset x = 0)
    (hv : planeVelocity velocity normal ≠ 0) :
    ∀ᶠ t in 𝓝 x,
      (x < t → 0 < planeVelocity velocity normal * planeEquation γ normal offset t) ∧
      (t < x → planeVelocity velocity normal * planeEquation γ normal offset t < 0) ∧
      (planeEquation γ normal offset t = 0 ↔ t = x) :=
  nonzero_derivative_crossing (planeEquation_derivative γ velocity normal offset x hd) hv hz

/-- Differentiate the affine volume when just the fourth vertex moves on the
source. The coefficient is the source velocity's component normal to the plane
of the other three vertices, expressed as a scalar triple product. -/
theorem one_vertex_volume_derivative (γ : ℝ → Fin 3 → ℝ)
    (A B C velocity : Fin 3 → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun t => γ t i) (velocity i) x) :
    HasDerivAt (fun t => scalarTriple (B - A) (C - A) (γ t - A))
      (scalarTriple (B - A) (C - A) velocity) x := by
  have he (i : Fin 3) := (hd i).sub_const (A i)
  exact (((((he 2).const_mul ((C - A) 1)).sub ((he 1).const_mul ((C - A) 2))).const_mul
    ((B - A) 0)).sub
    ((((he 2).const_mul ((C - A) 0)).sub ((he 0).const_mul ((C - A) 2))).const_mul
      ((B - A) 1))).add
    ((((he 1).const_mul ((C - A) 0)).sub ((he 0).const_mul ((C - A) 1))).const_mul
      ((B - A) 2))

theorem one_vertex_volume_crossing (γ : ℝ → Fin 3 → ℝ)
    (A B C velocity : Fin 3 → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun t => γ t i) (velocity i) x)
    (hz : scalarTriple (B - A) (C - A) (γ x - A) = 0)
    (hv : scalarTriple (B - A) (C - A) velocity ≠ 0) :
    ∀ᶠ t in 𝓝 x,
      (x < t → 0 < scalarTriple (B - A) (C - A) velocity *
        scalarTriple (B - A) (C - A) (γ t - A)) ∧
      (t < x → scalarTriple (B - A) (C - A) velocity *
        scalarTriple (B - A) (C - A) (γ t - A) < 0) ∧
      (scalarTriple (B - A) (C - A) (γ t - A) = 0 ↔ t = x) :=
  nonzero_derivative_crossing (one_vertex_volume_derivative γ A B C velocity x hd) hv hz

end KnotRemanence
