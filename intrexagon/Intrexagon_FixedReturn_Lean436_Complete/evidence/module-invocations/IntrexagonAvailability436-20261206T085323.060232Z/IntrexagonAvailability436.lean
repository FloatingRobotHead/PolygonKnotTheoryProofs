import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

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

/-- A supporting halfspace excludes interior hull membership. -/
theorem not_mem_hull_interior_of_support {S : Set E} {p : E}
    (L : E →L[ℝ] ℝ) (nz : L ≠ 0) (support : ∀ x ∈ S, L p ≤ L x) :
    p ∉ interior (convexHull ℝ S) := by
  intro inside
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact nz (ContinuousLinearMap.ext h)
  let w := (L v)⁻¹ • v
  have one : L w = 1 := by simp [w,hv]
  have hullSupport : convexHull ℝ S ⊆ {x | L p ≤ L x} :=
    convexHull_min support ((convex_Ici (L p)).linear_preimage L.toLinearMap)
  have cont : Continuous (fun r : ℝ => p-r • w) := by fun_prop
  have near : ∀ᶠ r in 𝓝 (0:ℝ), p-r • w ∈ convexHull ℝ S := by
    have e := cont.continuousAt.eventually (mem_interior_iff_mem_nhds.mp inside)
    simpa using e
  obtain ⟨r,hr,rp⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0)).exists
  have h := hullSupport hr
  change L p ≤ L (p-r • w) at h
  simp only [map_sub,map_smul,one,smul_eq_mul,mul_one] at h
  linarith [rp]

/-- A continuous nonvanishing arc on a compact interval has a continuous
complex logarithm on that interval, hence a continuous real polar angle. -/
theorem continuous_log_on_interval {f : ℝ → ℂ} {a b : ℝ} (ab : a ≤ b)
    (cf : ContinuousOn f (Icc a b)) (nonzero : ∀ s ∈ Icc a b, f s ≠ 0) :
    ∃ g : C(Icc a b,ℂ), ∀ s : Icc a b, Complex.exp (g s) = f s := by
  letI : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace
    ⟨a,left_mem_Icc.mpr ab⟩
  letI : LocallyPathConnectedSpace (Icc a b) := (convex_Icc a b).locallyPathConnectedSpace
  have simply : IsSimplyConnected (univ : Set (Icc a b)) :=
    (Homeomorph.Set.univ (Icc a b)).toHomotopyEquiv.simplyConnectedSpace
  have c : Continuous (fun s : Icc a b => f s) := continuousOn_iff_continuous_restrict.mp cf
  obtain ⟨g,cg,eg⟩ := Complex.exists_continuousOn_eqOn_exp_comp simply isOpen_univ
    c.continuousOn (by rintro ⟨s,_,eq⟩; exact nonzero s s.property eq)
  exact ⟨⟨g,continuousOn_univ.mp cg⟩,fun s => eg (mem_univ s)⟩

private noncomputable def angleFunctional (k : ℝ) : ℂ →L[ℝ] ℝ :=
  Real.cos k • Complex.reCLM + Real.sin k • Complex.imCLM

private theorem angleFunctional_nonzero (k : ℝ) : angleFunctional k ≠ 0 := by
  intro zero
  have eq := congrArg (fun L : ℂ →L[ℝ] ℝ => L ⟨Real.cos k,Real.sin k⟩) zero
  change Real.cos k * Real.cos k + Real.sin k * Real.sin k = 0 at eq
  nlinarith [Real.cos_sq_add_sin_sq k]

private theorem angleFunctional_exp (k : ℝ) (z : ℂ) :
    angleFunctional k (Complex.exp z) = Real.exp z.re * Real.cos (z.im-k) := by
  simp only [angleFunctional,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul,Complex.exp_re,Complex.exp_im,Real.cos_sub]
  ring

/-- Interior hull membership forces the lifted angular range to exceed π. -/
theorem angular_range_gt_pi {f : ℝ → ℂ} {a b : ℝ} {p : ℂ}
    (g : C(Icc a b,ℂ)) (eg : ∀ s : Icc a b, Complex.exp (g s) = f s-p)
    (inside : p ∈ interior (convexHull ℝ (f '' Icc a b)))
    {lo hi : ℝ} (range : ∀ s : Icc a b, (g s).im ∈ Icc lo hi) :
    Real.pi < hi-lo := by
  by_contra! width
  let k := lo+Real.pi/2
  apply not_mem_hull_interior_of_support (angleFunctional k) (angleFunctional_nonzero k) ?_ inside
  rintro _ ⟨s,hs,rfl⟩
  have h := range ⟨s,hs⟩
  have cospos : 0 ≤ Real.cos ((g ⟨s,hs⟩).im-k) :=
    Real.cos_nonneg_of_mem_Icc (by dsimp [k]; constructor <;> linarith [h.1,h.2])
  have ne : 0 ≤ angleFunctional k (f s-p) := by
    rw [←eg ⟨s,hs⟩,angleFunctional_exp]
    exact mul_nonneg (Real.exp_pos _).le cospos
  simpa only [map_sub,sub_nonneg] using ne

end Trefoil.Intrexagon.Availability
