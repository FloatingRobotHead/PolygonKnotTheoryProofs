import TrexagonCompat
import Trefoil.Statement
import Trefoil.Planarity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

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
    exact (cont.tendsto' 0 p (by simp)).eventually (mem_interior_iff_mem_nhds.mp inside)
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
  let : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace
    ⟨a,left_mem_Icc.mpr ab⟩
  let : LocallyPathConnectedSpace (Icc a b) := (convex_Icc a b).locallyPathConnectedSpace
  have simply : IsSimplyConnected (univ : Set (Icc a b)) :=
    (Homeomorph.Set.univ (Icc a b)).toHomotopyEquiv.simplyConnectedSpace
  have c : Continuous (fun s : Icc a b => f s) := continuousOn_iff_continuous_domRestrict.mp cf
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
  simp only [angleFunctional,add_apply,smul_apply,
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

private theorem opposite_of_angle_pi {z w : ℂ} (angle : w.im = z.im+Real.pi) :
    ∃ r > (0:ℝ), Complex.exp w = -r • Complex.exp z := by
  let d := w.re-z.re
  have eq : w = z+(d:ℂ)+(Real.pi:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [d]
    linarith
  refine ⟨Real.exp d,Real.exp_pos _,?_⟩
  rw [eq,Complex.exp_add,Complex.exp_add,Complex.exp_pi_mul_I]
  rw [← Complex.ofReal_exp]
  simp only [Complex.real_smul,Complex.ofReal_neg]
  ring

/-- A continuous arc avoiding `p`, whose convex hull contains `p` in its
interior, has a proper chord through `p` with both source endpoints interior
and outside any prescribed finite set.  This is the angular selection step;
choosing the finite angular-critical set yields transverse endpoints. -/
theorem proper_chord_avoiding_finite {f : ℝ → ℂ} {a b : ℝ} {p : ℂ}
    (ab : a < b) (cf : ContinuousOn f (Icc a b))
    (avoid : ∀ s ∈ Icc a b, f s ≠ p)
    (inside : p ∈ interior (convexHull ℝ (f '' Icc a b)))
    {B : Set ℝ} (finite : B.Finite) :
    ∃ u ∈ Ioo a b, u ∉ B ∧ ∃ v ∈ Ioo a b, v ∉ B ∧ u ≠ v ∧
      ∃ t ∈ Ioo (0:ℝ) 1, (1-t) • f u+t • f v = p := by
  classical
  let X := Icc a b
  let : Nonempty X := ⟨⟨a,left_mem_Icc.mpr ab.le⟩⟩
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨g,eg⟩ := continuous_log_on_interval ab.le (cf.sub continuousOn_const)
    (fun s hs => sub_ne_zero.mpr (avoid s hs))
  let θ : C(X,ℝ) := ⟨fun s => (g s).im,Complex.continuous_im.comp g.continuous⟩
  obtain ⟨lo,_,minimal⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set X).Nonempty) θ.continuous.continuousOn
  obtain ⟨hi,_,maximal⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set X).Nonempty) θ.continuous.continuousOn
  have rangeBound (s : X) : (g s).im ∈ Icc (θ lo) (θ hi) :=
    ⟨minimal (mem_univ s),maximal (mem_univ s)⟩
  have width := angular_range_gt_pi g eg inside rangeBound
  let θall (s : ℝ) := if hs : s ∈ Icc a b then θ ⟨s,hs⟩ else 0
  let banned := B ∪ ({a,b} : Set ℝ)
  let angles := θall '' banned
  have fa : angles.Finite := (finite.union (toFinite _)).image _
  let forbidden := angles ∪ (fun x : ℝ => x-Real.pi) '' angles
  have finiteForbidden : forbidden.Finite := fa.union (fa.image _)
  obtain ⟨q,hq,free⟩ := ((Set.Ioo_infinite (show θ lo < θ hi-Real.pi by linarith)).sdiff
    finiteForbidden).nonempty
  have qFree : q ∉ angles := fun h => free (Or.inl h)
  have qpFree : q+Real.pi ∉ angles := by
    intro h
    exact free (Or.inr ⟨q+Real.pi,h,by ring⟩)
  have interval := (isPreconnected_range θ.continuous).ordConnected.out
    (mem_range_self lo) (mem_range_self hi)
  obtain ⟨u,ueq⟩ := interval (show q ∈ Icc (θ lo) (θ hi) by
    constructor <;> linarith [hq.1,hq.2,Real.pi_pos])
  obtain ⟨v,veq⟩ := interval (show q+Real.pi ∈ Icc (θ lo) (θ hi) by
    constructor <;> linarith [hq.1,hq.2,Real.pi_pos])
  have uFree : (u:ℝ) ∉ banned := by
    intro h
    apply qFree
    refine ⟨u,h,?_⟩
    dsimp only [θall]
    split_ifs with h
    · exact ueq
    · exact False.elim (h u.property)
  have vFree : (v:ℝ) ∉ banned := by
    intro h
    apply qpFree
    refine ⟨v,h,?_⟩
    dsimp only [θall]
    split_ifs with h
    · exact veq
    · exact False.elim (h v.property)
  have uI : (u:ℝ) ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne u.property.1 ?_,lt_of_le_of_ne u.property.2 ?_⟩
    · intro eq; exact uFree (Or.inr (by simp [eq]))
    · intro eq; exact uFree (Or.inr (by simp [eq]))
  have vI : (v:ℝ) ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne v.property.1 ?_,lt_of_le_of_ne v.property.2 ?_⟩
    · intro eq; exact vFree (Or.inr (by simp [eq]))
    · intro eq; exact vFree (Or.inr (by simp [eq]))
  have uv : (u:ℝ) ≠ v := by
    intro eq
    have same : u = v := Subtype.ext eq
    rw [same] at ueq
    linarith [Real.pi_pos]
  have angle : (g v).im = (g u).im+Real.pi := by change θ v = θ u+Real.pi; rw [ueq,veq]
  obtain ⟨r,rp,opp⟩ := opposite_of_angle_pi angle
  rw [eg u,eg v] at opp
  change f v-p = -r • (f u-p) at opp
  let t := 1/(1+r)
  have denom : 0 < 1+r := by linarith
  have ht : t ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos one_pos denom,(div_lt_one denom).mpr (by linarith)⟩
  have scalar : 1-t-t*r = 0 := by dsimp [t]; field_simp; ring
  have zero : (1-t) • (f u-p)+t • (f v-p) = 0 := by
    rw [opp]
    calc
      _ = (1-t-t*r) • (f u-p) := by module
      _ = 0 := by rw [scalar,zero_smul]
  refine ⟨u,uI,fun h => uFree (Or.inl h),v,vI,fun h => vFree (Or.inl h),uv,t,ht,?_⟩
  calc
    _ = p+((1-t) • (f u-p)+t • (f v-p)) := by module
    _ = p := by rw [zero,add_zero]


private theorem ratio_constant_on_interval {f g : ℝ → ℝ} {a b x : ℝ}
    (af : AnalyticOnNhd ℝ f (Icc a b)) (ag : AnalyticOnNhd ℝ g (Icc a b))
    (hx : x ∈ Ioo a b) (gx : g x ≠ 0)
    (flat : ∀ s ∈ Icc a b, deriv f s*g s-f s*deriv g s=0) :
    ∃ c : ℝ, ∀ s ∈ Icc a b, f s = c*g s := by
  have xc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  let c := f x/g x
  have analyticRatio : AnalyticAt ℝ (fun s => f s/g s) x := (af x xc).div (ag x xc) gx
  have derivativeZero : ∀ᶠ s in 𝓝 x, deriv (fun s => f s/g s) s=0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx,(ag x xc).continuousAt.eventually_ne gx] with s hs nz
    change deriv (f/g) s=0
    rw [deriv_div (af s (Ioo_subset_Icc_self hs)).differentiableAt
      (ag s (Ioo_subset_Icc_self hs)).differentiableAt nz,flat s (Ioo_subset_Icc_self hs),zero_div]
  obtain ⟨r,rp,H⟩ := Metric.mem_nhds_iff.mp
    (analyticRatio.eventually_analyticAt.and derivativeZero)
  have locallyConstant : ∀ᶠ s in 𝓝 x, f s/g s=c := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds x rp)
    intro s hs
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
      (fun z hz => (H hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz => (H hz).2) hs (Metric.mem_ball_self rp)
  have zeroNear : ∀ᶠ s in 𝓝 x, f s-c*g s=0 := by
    filter_upwards [locallyConstant,(ag x xc).continuousAt.eventually_ne gx] with s eq nz
    exact sub_eq_zero.mpr ((div_eq_iff nz).mp eq)
  have az : AnalyticOnNhd ℝ (fun s => f s-c*g s) (Icc a b) := fun s hs =>
    (af s hs).sub (analyticAt_const.mul (ag s hs))
  have ident := az.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc xc zeroNear
  exact ⟨c,fun s hs => sub_eq_zero.mp (ident hs)⟩

private theorem complex_pair_independent {z w : ℂ}
    (nonzero : z.re*w.im-z.im*w.re ≠ 0) : LinearIndependent ℝ ![z,w] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d eq
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,Complex.zero_re,Complex.zero_im] at re im
  constructor
  · apply (mul_eq_zero.mp (show c*(z.re*w.im-z.im*w.re)=0 by
      linear_combination w.im*re-w.re*im)).resolve_right nonzero
  · apply (mul_eq_zero.mp (show d*(z.re*w.im-z.im*w.re)=0 by
      linear_combination z.re*im-z.im*re)).resolve_right nonzero

/-- For an analytic arc avoiding an interior hull point, only finitely many
source parameters have a radial tangent.  The interior hull hypothesis itself
excludes the identically radial case; no separate nonplanarity theorem is used. -/
theorem finite_radial_tangencies {f : ℝ → ℂ} {a b : ℝ} {p : ℂ}
    (ab : a < b) (af : AnalyticOnNhd ℝ f (Icc a b))
    (avoid : ∀ s ∈ Icc a b, f s ≠ p)
    (inside : p ∈ interior (convexHull ℝ (f '' Icc a b))) :
    {s ∈ Icc a b | ¬ LinearIndependent ℝ ![f s-p,deriv f s]}.Finite := by
  let R (s : ℝ) := (f s-p).re
  let I (s : ℝ) := (f s-p).im
  have ar : AnalyticOnNhd ℝ R (Icc a b) := fun s hs =>
    (Complex.reCLM.analyticAt _).comp ((af s hs).sub analyticAt_const)
  have ai : AnalyticOnNhd ℝ I (Icc a b) := fun s hs =>
    (Complex.imCLM.analyticAt _).comp ((af s hs).sub analyticAt_const)
  have dr s (hs : s ∈ Icc a b) : deriv R s=(deriv f s).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((af s hs).differentiableAt.hasDerivAt.sub_const p)).deriv
  have di s (hs : s ∈ Icc a b) : deriv I s=(deriv f s).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      ((af s hs).differentiableAt.hasDerivAt.sub_const p)).deriv
  let W (s : ℝ) := deriv R s*I s-R s*deriv I s
  have aw : AnalyticOnNhd ℝ W (Icc a b) := fun s hs =>
    ((ar s hs).deriv.mul (ai s hs)).sub ((ar s hs).mul (ai s hs).deriv)
  have notFlat : ¬ ∀ s ∈ Icc a b, W s=0 := by
    intro flat
    let x := (a+b)/2
    have hx : x ∈ Ioo a b := by dsimp [x]; constructor <;> linarith
    have xc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have line : ∃ L : ℂ →L[ℝ] ℝ, L ≠ 0 ∧ ∀ s ∈ Icc a b, L (f s-p)=0 := by
      by_cases ix : I x ≠ 0
      · obtain ⟨c,eq⟩ := ratio_constant_on_interval ar ai hx ix flat
        refine ⟨Complex.reCLM-c • Complex.imCLM,?_,?_⟩
        · intro zero
          have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) zero
          norm_num at h
        · intro s hs
          change R s-c*I s=0
          exact sub_eq_zero.mpr (eq s hs)
      · have rx : R x ≠ 0 := by
          intro zero
          apply avoid x xc
          apply sub_eq_zero.mp
          apply Complex.ext
          · exact zero
          · exact not_ne_iff.mp ix
        obtain ⟨c,eq⟩ := ratio_constant_on_interval ai ar hx rx (fun s hs => by
          have h := flat s hs
          dsimp [W] at h
          linarith)
        refine ⟨Complex.imCLM-c • Complex.reCLM,?_,?_⟩
        · intro zero
          have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) zero
          norm_num at h
        · intro s hs
          change I s-c*R s=0
          exact sub_eq_zero.mpr (eq s hs)
    obtain ⟨L,nz,vanish⟩ := line
    apply not_mem_hull_interior_of_support L nz ?_ inside
    rintro _ ⟨s,hs,rfl⟩
    exact le_of_eq (sub_eq_zero.mp (by simpa only [map_sub] using vanish s hs)).symm
  have finiteW : {s ∈ Icc a b | W s=0}.Finite := by
    by_contra infinite
    obtain ⟨z,hz,acc⟩ := (show {s ∈ Icc a b | W s=0}.Infinite from infinite).exists_accPt_of_subset_isCompact isCompact_Icc (fun _ h => h.1)
    have frequentlyZero := (frequently_mem_iff_neBot.mpr acc).mono (fun s hs => hs.2)
    have ident := aw.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hz frequentlyZero
    exact notFlat (fun s hs => ident hs)
  apply finiteW.subset
  intro s hs
  refine ⟨hs.1,?_⟩
  by_contra nonzero
  apply hs.2
  apply complex_pair_independent
  intro zero
  apply nonzero
  dsimp [W]
  rw [dr s hs.1,di s hs.1]
  dsimp only [R,I]
  linear_combination -zero


/-- An analytic arc avoiding an interior hull point has an original chord
through that point, with two transverse, strictly interior source endpoints.
The endpoints may also avoid any prescribed finite set. -/
theorem proper_transverse_chord_avoiding_finite {f : ℝ → ℂ} {a b : ℝ} {p : ℂ}
    (ab : a < b) (af : AnalyticOnNhd ℝ f (Icc a b))
    (avoid : ∀ s ∈ Icc a b, f s ≠ p)
    (inside : p ∈ interior (convexHull ℝ (f '' Icc a b)))
    {B : Set ℝ} (finite : B.Finite) :
    ∃ u ∈ Ioo a b, u ∉ B ∧ ∃ v ∈ Ioo a b, v ∉ B ∧ u < v ∧
      ∃ t ∈ Ioo (0:ℝ) 1, (1-t) • f u+t • f v = p ∧
        LinearIndependent ℝ ![f v-f u,deriv f u] ∧
        LinearIndependent ℝ ![f v-f u,deriv f v] := by
  let critical := {s ∈ Icc a b | ¬ LinearIndependent ℝ ![f s-p,deriv f s]}
  have finiteCritical : critical.Finite := finite_radial_tangencies ab af avoid inside
  obtain ⟨u,hu,freeU,v,hv,freeV,uv,t,ht,combo⟩ :=
    proper_chord_avoiding_finite ab af.continuousOn avoid inside (finiteCritical.union finite)
  have radialU : LinearIndependent ℝ ![f u-p,deriv f u] := by
    by_contra h
    exact freeU (Or.inl ⟨Ioo_subset_Icc_self hu,h⟩)
  have radialV : LinearIndependent ℝ ![f v-p,deriv f v] := by
    by_contra h
    exact freeV (Or.inl ⟨Ioo_subset_Icc_self hv,h⟩)
  have uEq : f u-p = -t • (f v-f u) := by rw [←combo]; module
  have vEq : f v-p = (1-t) • (f v-f u) := by rw [←combo]; module
  rw [uEq] at radialU
  rw [vEq] at radialV
  have transU : LinearIndependent ℝ ![f v-f u,deriv f u] := by
    exact (LinearIndependent.pair_smul_smul_iff
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ht.1.ne')) (isUnit_one : IsUnit (1:ℝ))).mp
      (by simpa only [one_smul] using radialU)
  have transV : LinearIndependent ℝ ![f v-f u,deriv f v] := by
    exact (LinearIndependent.pair_smul_smul_iff
      (isUnit_iff_ne_zero.mpr (sub_pos.mpr ht.2).ne') (isUnit_one : IsUnit (1:ℝ))).mp
      (by simpa only [one_smul] using radialV)
  have uB : u ∉ B := fun h => freeU (Or.inr h)
  have vB : v ∉ B := fun h => freeV (Or.inr h)
  rcases lt_or_gt_of_ne uv with before | after
  · exact ⟨u,hu,uB,v,hv,vB,before,t,ht,combo,transU,transV⟩
  · refine ⟨v,hv,vB,u,hu,uB,after,1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_,?_,?_⟩
    · calc
        _ = (1-t) • f u+t • f v := by module
        _ = p := combo
    · simpa only [neg_sub] using (LinearIndependent.pair_neg_left_iff.mpr transV)
    · simpa only [neg_sub] using (LinearIndependent.pair_neg_left_iff.mpr transU)

/-- The planar availability criterion. Endpoints are original source points;
the chord is proper and transverse at both strictly interior endpoints. -/
theorem interior_hull_iff_transverse_chord {f : ℝ → ℂ} {a b : ℝ} {p : ℂ}
    (ab : a < b) (af : AnalyticOnNhd ℝ f (Icc a b))
    (avoid : ∀ s ∈ Icc a b, f s ≠ p)
    (full : (interior (convexHull ℝ (f '' Icc a b))).Nonempty) :
    p ∈ interior (convexHull ℝ (f '' Icc a b)) ↔
      ∃ u ∈ Ioo a b, ∃ v ∈ Ioo a b, u < v ∧ ∃ t ∈ Ioo (0:ℝ) 1,
        (1-t) • f u+t • f v = p ∧
        LinearIndependent ℝ ![f v-f u,deriv f u] ∧
        LinearIndependent ℝ ![f v-f u,deriv f v] := by
  constructor
  · intro inside
    obtain ⟨u,hu,_,v,hv,_,order,t,ht,eq,tu,tv⟩ :=
      proper_transverse_chord_avoiding_finite ab af avoid inside (finite_empty : (∅ : Set ℝ).Finite)
    exact ⟨u,hu,v,hv,order,t,ht,eq,tu,tv⟩
  · rintro ⟨u,hu,v,hv,_,t,ht,eq,tu,_⟩
    rw [←eq]
    exact transverse_chord_mem_hull_interior full hu (Ioo_subset_Icc_self hv) ht
      (af u (Ioo_subset_Icc_self hu)).differentiableAt tu


/-- A finite-dimensional set not contained in any affine hyperplane has
convex hull with nonempty interior. -/
theorem hull_interior_nonempty_of_no_flat_functional [FiniteDimensional ℝ F]
    {S : Set F} (nonempty : S.Nonempty)
    (notFlat : ∀ (L : F →L[ℝ] ℝ), L ≠ 0 → ∀ c : ℝ, ¬ ∀ y ∈ S, L y=c) :
    (interior (convexHull ℝ S)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ F F nonempty).mpr
  by_contra ne
  obtain ⟨L,nz,kernel⟩ := (vectorSpan ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  obtain ⟨y,hy⟩ := nonempty
  let N : F →L[ℝ] ℝ := L.toContinuousLinearMap
  have nn : N ≠ 0 := by
    intro eq
    exact nz (congrArg ContinuousLinearMap.toLinearMap eq)
  apply notFlat N nn (N y)
  intro z hz
  have zero := kernel (vsub_mem_vectorSpan ℝ hz hy)
  change L (z-y)=0 at zero
  change L z=L y
  exact sub_eq_zero.mp (by simpa only [map_sub] using zero)

/-- Every nondegenerate interval of a nonplanar analytic knot has a
full-dimensional hull in a positive, full radial chart. -/
theorem projected_knot_hull_interior_nonempty [FiniteDimensional ℝ F]
    (K : AnalyticKnot) (nonplanar : ¬ LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] F)
    (chart : Function.Surjective (fun x => (ρ x,P x)))
    {A : Space} {a b : ℝ} (ab : a < b)
    (positive : ∀ s ∈ Icc a b, 0 < ρ (K.curve s-A)) :
    (interior (convexHull ℝ
      ((fun s => (ρ (K.curve s-A))⁻¹ • P (K.curve s-A)) '' Icc a b))).Nonempty := by
  apply hull_interior_nonempty_of_no_flat_functional
    ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr ab.le)⟩
  intro L nz c flat
  let N := c • ρ-L.comp P
  have nn : N ≠ 0 := lifted_functional_nonzero ρ P chart L nz c
  have zeroOn s (hs : s ∈ Icc a b) : N (K.curve s-A)=0 := by
    have h := flat _ (mem_image_of_mem _ hs)
    change L ((ρ (K.curve s-A))⁻¹ • P (K.curve s-A))=c at h
    rw [map_smul,smul_eq_mul,inv_mul_eq_div] at h
    change c*ρ (K.curve s-A)-L (P (K.curve s-A))=0
    rw [(div_eq_iff (positive s hs).ne').mp h]
    ring
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := by dsimp [x]; constructor <;> linarith
  have near : ∀ᶠ s in 𝓝 x, N (K.curve s-A)=0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact zeroOn s (Ioo_subset_Icc_self hs)
  have an : AnalyticOnNhd ℝ (fun s => N (K.curve s-A)) univ := fun s _ =>
    (N.analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)
  have ident := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) near
  have constant s : N (K.curve s)=N A :=
    sub_eq_zero.mp (by simpa only [map_sub,Pi.zero_apply] using ident (mem_univ s))
  exact nonplanar ⟨N,nn,fun s => (constant s).trans (constant 0).symm⟩


/-- Positive radial projection is analytic along the original knot interval. -/
theorem projected_knot_analyticOnNhd (K : AnalyticKnot)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] F)
    {A : Space} {a b : ℝ}
    (positive : ∀ s ∈ Icc a b, 0 < ρ (K.curve s-A)) :
    AnalyticOnNhd ℝ (fun s => (ρ (K.curve s-A))⁻¹ • P (K.curve s-A)) (Icc a b) := by
  intro s hs
  have centered : AnalyticAt ℝ (fun u => K.curve u-A) s :=
    (K.analytic s trivial).sub analyticAt_const
  exact (((ρ.analyticAt _).comp centered).inv (positive s hs).ne').fun_smul
    ((P.analyticAt _).comp centered)

end Trefoil.Intrexagon.Availability
