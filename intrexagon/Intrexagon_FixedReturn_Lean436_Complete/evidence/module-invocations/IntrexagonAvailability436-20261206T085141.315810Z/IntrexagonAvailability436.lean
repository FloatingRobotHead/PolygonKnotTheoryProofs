import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Availability and supporting planes

The convex hull here is formed from the projected original arc. A missing
interior hull point has a supporting halfplane; its inverse image under a
positive radial chart is a supporting plane through the actual return.
-/

namespace Trefoil.Intrexagon.Availability
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Separation of a point outside the interior of the projected hull. -/
theorem projected_support {S : Set F} {p : F}
    (full : (interior (convexHull ℝ S)).Nonempty)
    (outside : p ∉ interior (convexHull ℝ S)) :
    ∃ L : F →L[ℝ] ℝ, L ≠ 0 ∧ ∀ y ∈ S, L y ≤ L p := by
  obtain ⟨L,nonzero,support⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ S) outside full
  exact ⟨L,nonzero,fun y hy => support y (subset_convexHull ℝ S hy)⟩

/-- A functional on a full radial chart gives a nonzero plane functional. -/
theorem lifted_functional_nonzero (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    (chart : Function.Surjective (fun x => (ρ x,P x)))
    (L : F →L[ℝ] ℝ) (nonzero : L ≠ 0) (c : ℝ) :
    c • ρ - L.comp P ≠ 0 := by
  intro zero
  apply nonzero
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,hx⟩ := chart (0,y)
  have depth : ρ x = 0 := congrArg Prod.fst hx
  have screen : P x = y := congrArg Prod.snd hx
  have eq := congrArg (fun M : E →L[ℝ] ℝ => M x) zero
  simpa [depth,screen] using eq

/-- A projected supporting halfplane lifts to a genuine supporting plane
through both ends of the return. No auxiliary chord points are added to `S`. -/
theorem supporting_plane_of_not_mem_projected_hull
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    (chart : Function.Surjective (fun x => (ρ x,P x)))
    {A D : E} {S : Set E} (depthD : 0 < ρ (D-A))
    (positive : ∀ x ∈ S, 0 < ρ (x-A))
    (full : (interior (convexHull ℝ
      ((fun x => (ρ (x-A))⁻¹ • P (x-A)) '' S))).Nonempty)
    (outside : (ρ (D-A))⁻¹ • P (D-A) ∉ interior (convexHull ℝ
      ((fun x => (ρ (x-A))⁻¹ • P (x-A)) '' S))) :
    ∃ H : E →L[ℝ] ℝ, H ≠ 0 ∧ H D = H A ∧ ∀ x ∈ S, H A ≤ H x := by
  obtain ⟨L,nz,bound⟩ := projected_support full outside
  let c := L ((ρ (D-A))⁻¹ • P (D-A))
  let H := c • ρ - L.comp P
  have formula (x : E) : H x = c * ρ x - L (P x) := rfl
  have returnZero : H (D-A) = 0 := by
    rw [formula]
    simp only [c,map_smul,smul_eq_mul]
    field_simp
    ring
  refine ⟨H,lifted_functional_nonzero ρ P chart L nz c,
    sub_eq_zero.mp (by simpa only [map_sub] using returnZero),?_⟩
  intro x hx
  have b := bound _ (mem_image_of_mem _ hx)
  change L ((ρ (x-A))⁻¹ • P (x-A)) ≤ c at b
  rw [map_smul,smul_eq_mul,inv_mul_eq_div] at b
  have h := (div_le_iff₀ (positive x hx)).mp b
  have nonnegative : 0 ≤ H (x-A) := by rw [formula]; linarith
  simpa only [map_sub,sub_nonneg] using nonnegative

/-- A transverse original chord through a point places that point in the
interior of the projected convex hull. One transverse endpoint suffices. -/
theorem transverse_chord_mem_hull_interior {f : ℝ → ℂ} {a b u v t : ℝ}
    (full : (interior (convexHull ℝ (f '' Icc a b))).Nonempty)
    (hu : u ∈ Ioo a b) (hv : v ∈ Icc a b) (ht : t ∈ Ioo (0:ℝ) 1)
    (df : DifferentiableAt ℝ f u)
    (transverse : LinearIndependent ℝ ![f v-f u,deriv f u]) :
    (1-t) • f u + t • f v ∈ interior (convexHull ℝ (f '' Icc a b)) := by
  by_contra outside
  obtain ⟨L,nz,bound⟩ := projected_support full outside
  let p := (1-t) • f u+t • f v
  have atU : L (f u) ≤ L p := bound _ ⟨u,Ioo_subset_Icc_self hu,rfl⟩
  have atV : L (f v) ≤ L p := bound _ ⟨v,hv,rfl⟩
  have combo : L p = (1-t)*L (f u)+t*L (f v) := by
    simp only [p,map_add,map_smul,smul_eq_mul]
  have eqU : L (f u) = L p := by
    apply le_antisymm atU
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h),
      mul_nonneg ht.1.le (sub_nonneg.mpr atV)]
  have eqV : L (f v) = L p := by
    apply le_antisymm atV
    by_contra! h
    nlinarith [mul_pos ht.1 (sub_pos.mpr h)]
  have max : IsLocalMax (fun s => L (f s)) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    rw [eqU]
    exact bound _ ⟨s,Ioo_subset_Icc_self hs,rfl⟩
  have velocity : L (deriv f u) = 0 := max.hasDerivAt_eq_zero
    (L.hasFDerivAt.comp_hasDerivAt u df.hasDerivAt)
  let w : Fin 2 → ℂ := ![f v-f u,deriv f u]
  have zero (i : Fin 2) : L (w i) = 0 := by
    fin_cases i
    · simp [w,map_sub,eqU,eqV]
    · exact velocity
  have kernel : Submodule.span ℝ (range w) ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact zero i)
  have spans : Submodule.span ℝ (range w) = ⊤ :=
    transverse.span_eq_top_of_card_eq_finrank (by simp)
  rw [spans] at kernel
  exact nz (ContinuousLinearMap.ext (fun x =>
    kernel (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ ℂ))))

end Trefoil.Intrexagon.Availability
