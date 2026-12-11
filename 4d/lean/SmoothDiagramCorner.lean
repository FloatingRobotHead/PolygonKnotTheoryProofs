import KnotRemanence.DescendingStripAlignment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/-! Local smoothing for a polygon projection. In graph coordinates both
branches have the same first-coordinate speed. The ambient motion fixes
the complement of an arbitrarily small rectangle around the corner. -/
namespace KnotRemanence.CornerSmoothing
open Set Filter
open scoped Topology
open scoped ContDiff
noncomputable section

def corner (a b x : ℝ) := a * min x 0 + b * max x 0

def rounded (a b δ x : ℝ) :=
  (1 - Real.smoothTransition ((x+δ)/(2*δ))) * (a*x) +
    Real.smoothTransition ((x+δ)/(2*δ)) * (b*x)

theorem smooth_rounded (a b δ : ℝ) : ContDiff ℝ ∞ (rounded a b δ) := by
  unfold rounded
  fun_prop

theorem rounded_outside {a b δ x : ℝ} (hδ : 0 < δ) (outside : ¬ |x| < δ) :
    rounded a b δ x = corner a b x := by
  rcases le_or_gt x 0 with h|h
  · have hx : x ≤ -δ := by rw [abs_of_nonpos h] at outside; linarith
    have e := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : x+δ ≤ 0) (by positivity : 0≤2*δ))
    simp [rounded,corner,e,h]
  · have hx : δ ≤ x := by simpa [abs_of_pos h] using outside
    have e := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity : 0<2*δ)).mpr (by linarith : 2*δ ≤ x+δ))
    simp [rounded,corner,e,h.le]

private theorem inside {a b δ x : ℝ} (hx : |x| < δ) :
    let M := (|a|+|b|+1)*δ
    |corner a b x| < M ∧ |rounded a b δ x| < M := by
  let M := (|a|+|b|+1)*δ
  have δpos := (abs_nonneg x).trans_lt hx
  have A : |a*x| < M := by
    rw [abs_mul]; dsimp [M]
    nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hx.le),
      mul_nonneg (abs_nonneg b) ((abs_nonneg x).trans hx.le)]
  have B : |b*x| < M := by
    rw [abs_mul]; dsimp [M]
    nlinarith [mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hx.le),
      mul_nonneg (abs_nonneg a) ((abs_nonneg x).trans hx.le)]
  constructor
  · rcases le_or_gt x 0 with h|h
    · simpa [corner,h] using A
    · simpa [corner,h.le] using B
  · let u := Real.smoothTransition ((x+δ)/(2*δ))
    have hu : 0 ≤ u := Real.smoothTransition.nonneg _
    have hv : u ≤ 1 := Real.smoothTransition.le_one _
    exact abs_lt.mpr ((convex_Ioo (-M) M) (abs_lt.mp A) (abs_lt.mp B)
      (sub_nonneg.mpr hv) hu (by ring : (1-u)+u=1))

/-- Smoothing inside a rectangle preserves its ambient diagram type.
The returned arc is a smooth injective immersion with the old parameters,
and agrees exactly with the original outside the prescribed width. -/
theorem round_corner_in_box (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ (g : ℝ → ℝ) (H : AmbientIsotopy ProjectionPlane),
      ContDiff ℝ ∞ (fun x : ℝ => (x,g x)) ∧
      Function.Injective (fun x : ℝ => (x,g x)) ∧
      (∀ x, deriv (fun s : ℝ => (s,g s)) x ≠ 0) ∧
      (∀ x, δ ≤ |x| → g x = corner a b x) ∧
      (∀ x, H.homeomorph 1 (x,corner a b x) = (x,g x)) ∧
      ∀ t (p : ProjectionPlane), δ ≤ |p.1| ∨ (|a|+|b|+1)*δ ≤ |p.2| →
        H.homeomorph t p = p := by
  let M := (|a|+|b|+1)*δ
  let S : DescendingStrip := {
    lower := fun _ => -M
    upper := fun _ => M
    src := corner a b
    dst := rounded a b δ
    hLower := continuous_const
    hUpper := continuous_const
    hSrc := by unfold corner; fun_prop
    hDst := (smooth_rounded a b δ).continuous
    interior := by
      intro x ne
      have hx : |x|<δ := by
        by_contra h
        exact ne (rounded_outside hδ h).symm
      exact ⟨abs_lt.mp (inside hx).1,abs_lt.mp (inside hx).2⟩ }
  let g := rounded a b δ
  have hg := smooth_rounded a b δ
  refine ⟨g,S.isotopy,contDiff_id.prodMk hg,fun _ _ h => congrArg Prod.fst h,?_,
    fun x hx => rounded_outside hδ (not_lt.mpr hx), S.isotopy_center,?_⟩
  · intro x
    have d := (hasDerivAt_id x).prodMk ((hg.differentiable (by simp) x).hasDerivAt)
    intro z
    have e := congrArg Prod.fst (d.deriv.symm.trans z)
    exact one_ne_zero e
  · intro t p h
    apply S.isotopy_fixed
    rintro ⟨ne,hh⟩
    rcases h with x|y
    · exact ne (rounded_outside hδ (not_lt.mpr x)).symm
    · exact (not_lt.mpr y) (abs_lt.mpr hh)

/-- Round one crossing-free graph corner of a complete planar diagram.
The curve can have further corners elsewhere. Its entire crossing list is
preserved, and the new shadow equals the old one near every listed visit.
Smooth regular points away from this corner stay smooth and regular. -/
theorem smooth_paired_corner {J : Type*} [Finite J] (C : PlanarPairedCurve J)
    (closed : IsClosedMap C.curve) (a b : ℝ)
    (graph : ∀ᶠ x in 𝓝 (0:ℝ), C.curve x=(x,corner a b x))
    (single : ∀ x, C.curve x=(0,0) → x=0) :
    ∃ (D : PlanarPairedCurve J) (H : AmbientIsotopy ProjectionPlane),
      D.endpoints = C.endpoints ∧ D.curve = H.homeomorph 1 ∘ C.curve ∧
      (∀ v, D.curve =ᶠ[𝓝 (C.endpoints v)] C.curve) ∧
      (∀ x, x=0 ∨ (ContDiffAt ℝ ∞ C.curve x ∧ deriv C.curve x ≠ 0) →
        ContDiffAt ℝ ∞ D.curve x ∧ deriv D.curve x ≠ 0) := by
  have origin : C.curve 0=(0,0) := by simpa [corner] using graph.self_of_nhds
  have off (v : J × Bool) : C.curve (C.endpoints v) ≠ (0,0) := by
    obtain ⟨j,e⟩ := v
    intro hit
    have eq := C.paired j
    have zero (k : Bool) : C.endpoints (j,k)=0 := by
      apply single
      cases e <;> cases k <;> first | exact hit | exact eq.trans hit | exact eq.symm.trans hit
    exact (C.ordered_endpoints j).ne ((zero false).trans (zero true).symm)
  let V := interior {x | C.curve x=(x,corner a b x)}
  have inV : (0:ℝ) ∈ V := mem_interior_iff_mem_nhds.mpr graph
  let forbidden := C.curve '' Vᶜ ∪ range (C.curve ∘ C.endpoints)
  have cf : IsClosed forbidden :=
    (closed _ isOpen_interior.isClosed_compl).union (finite_range _).isClosed
  have avoids : (0,0) ∉ forbidden := by
    rintro (⟨x,hx,e⟩|⟨v,e⟩)
    · exact hx (single x e ▸ inV)
    · exact off v e
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (cf.isOpen_compl.mem_nhds avoids)
  let K := |a|+|b|+1
  have k1 : 1≤K := by dsimp [K]; linarith [abs_nonneg a,abs_nonneg b]
  have k0 : 0<K := by linarith
  let δ := r/(2*K)
  have d0 : 0<δ := div_pos hr (by positivity)
  have kd : K*δ=r/2 := by dsimp [δ]; field_simp
  have dr : δ<r := by nlinarith [mul_nonneg (sub_nonneg.mpr k1) d0.le]
  obtain ⟨g,H,smooth,_,regular,_,on,fix⟩ := round_corner_in_box a b δ d0
  let D : PlanarPairedCurve J := {
    C with
    curve := H.homeomorph 1 ∘ C.curve
    continuous := (H.homeomorph 1).continuous.comp C.continuous
    paired := fun j => congrArg (H.homeomorph 1) (C.paired j)
    complete := fun x y ne eq => C.complete x y ne ((H.homeomorph 1).injective eq) }
  have fixedNear {z : ProjectionPlane} (bad : z∈forbidden) :
      ∀ᶠ w in 𝓝 z, H.homeomorph 1 w=w := by
    have far : r≤dist z (0,0) := le_of_not_gt (fun h => ball h bad)
    have radius : max δ (K*δ)<r := max_lt dr (by rw [kd]; linarith)
    have strict : max δ (K*δ)<dist z (0,0) := radius.trans_le far
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt strict] with w hw
    apply fix
    change max δ (K*δ)<dist w (0,0) at hw
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hw
    dsimp at hw
    simp only [sub_zero] at hw
    rcases lt_max_iff.mp hw with h|h
    · exact Or.inl ((le_max_left ..).trans h.le)
    · exact Or.inr ((le_max_right ..).trans h.le)
  refine ⟨D,H,rfl,rfl,fun v => (C.continuous.tendsto _).eventually
    (fixedNear (Or.inr (mem_range_self v))),?_⟩
  intro x hx
  by_cases hv : x∈V
  · have reach : D.curve =ᶠ[𝓝 x] (fun t => (t,g t)) := by
      filter_upwards [isOpen_interior.mem_nhds hv] with t ht
      change H.homeomorph 1 (C.curve t)=_
      rw [show C.curve t=(t,corner a b t) from interior_subset ht,on]
    exact ⟨smooth.contDiffAt.congr_of_eventuallyEq reach, reach.deriv_eq ▸ regular x⟩
  · have eq : D.curve =ᶠ[𝓝 x] C.curve :=
      (C.continuous.tendsto _).eventually (fixedNear (Or.inl ⟨x,hv,rfl⟩))
    rcases hx with rfl|⟨sm,rg⟩
    · exact (hv inV).elim
    · exact ⟨sm.congr_of_eventuallyEq eq,eq.deriv_eq ▸ rg⟩

end
end KnotRemanence.CornerSmoothing
