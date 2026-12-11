import CompactChartMotion
import PulledCrossings
import KnotRemanence.DescendingGraphComparison
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
open scoped ContDiff
noncomputable section

def normalRect : Set Plane := Icc (-2) 2 ×ˢ Icc (-1) 1

def normalPrism (z : ℝ) : Set PullSpace := Icc (pullPoint (-2) (-1) (z-1)) (pullPoint 2 1 (z+1))

theorem normal_mem {p : PullSpace} {z : ℝ} :
    p ∈ normalPrism z ↔ pullProjection p ∈ normalRect ∧ p 2 ∈ Icc (z-1) (z+1) := by
  constructor
  · intro h
    exact ⟨⟨⟨h.1 0,h.2 0⟩,⟨h.1 1,h.2 1⟩⟩,⟨h.1 2,h.2 2⟩⟩
  · rintro ⟨⟨hx,hy⟩,hz⟩
    constructor
    · intro i; fin_cases i
      · exact hx.1
      · exact hy.1
      · exact hz.1
    · intro i; fin_cases i
      · exact hx.2
      · exact hy.2
      · exact hz.2

private theorem normal_supported (z : ℝ) : CompactChartMotion.Supported (SmoothPull.motion z) (normalPrism z) := by
  intro t p hp
  apply SmoothPull.fixes_outside
  by_contra! bad
  apply hp
  apply normal_mem.mpr
  rcases bad with ⟨x,y,h⟩
  rcases abs_lt.mp x with ⟨x1,x2⟩
  rcases abs_lt.mp y with ⟨y1,y2⟩
  rcases abs_lt.mp h with ⟨z1,z2⟩
  exact ⟨⟨⟨x1.le,x2.le⟩,⟨y1.le,y2.le⟩⟩,⟨by linarith,by linarith⟩⟩

variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

private def xy (L : Scale E.a E.b B.width) (ρ : ℝ) (p : Plane) : Plane :=
  (L.f p.1, ρ*p.2)

private theorem xy_chart {ρ : ℝ} (hp : 0<ρ) :
    ∃ C : OpenPartialHomeomorph Plane Plane, (C : Plane → Plane)=xy B L ρ ∧ normalRect ⊆ C.source := by
  have sm : ContDiff ℝ ∞ (xy B L ρ) :=
    (L.smooth.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have inj : InjOn (xy B L ρ) normalRect := by
    intro x hx y hy h
    exact Prod.ext (L.increasing.injective (congrArg Prod.fst h))
      (mul_left_cancel₀ hp.ne' (congrArg Prod.snd h))
  have rk (p : Plane) : jac (xy B L ρ) p ≠ 0 := by
    have hx := ((L.smooth.differentiable (by simp) p.1).hasDerivAt).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ))
    have hy := (hasFDerivAt_snd (𝕜:=ℝ) (p:=p)).const_smul ρ
    have pred := (hx.prodMk hy).fderiv
    change fderiv ℝ (xy B L ρ) p = _ at pred
    rw [jac,pred]
    simpa [pullPlaneDet] using mul_ne_zero (L.positive_deriv p.1).ne' hp.ne'
  obtain ⟨C,eq,inside,_⟩ := compact_chart sm (isCompact_Icc.prod isCompact_Icc) inj (fun p _ => rk p)
  exact ⟨C,eq,inside⟩

/-- The actual spatial coordinates of the normalized model, including height. -/
def spatial (ρ : ℝ) (p : PullSpace) : PullSpace :=
  let q := B.chart (L.f (p 0),ρ*(p 1))
  pullPoint q.1 q.2 (p 2)

theorem spatial_chart {ρ : ℝ} (hp : 0<ρ) (hw : ρ≤B.width) :
    ∃ C : OpenPartialHomeomorph PullSpace PullSpace, (C : PullSpace → PullSpace) = spatial B L ρ ∧
      ∀ p, pullProjection p ∈ normalRect → p ∈ C.source := by
  obtain ⟨A,eq,rect⟩ := xy_chart B L hp
  let P := A.trans B.chart
  have mem {p : Plane} (h : p ∈ normalRect) : p ∈ P.source := by
    refine ⟨rect h,?_⟩
    change A p ∈ B.chart.source
    rw [show A p=xy B L ρ p from congrFun eq p]
    apply B.inside
    obtain ⟨l,r⟩ := L.range_bound p.1
    change _ ∧ -B.width ≤ ρ*p.2 ∧ ρ*p.2 ≤ B.width
    obtain ⟨v,w⟩ : -(1:ℝ) ≤ p.2 ∧ p.2 ≤ 1 := h.2
    exact ⟨⟨l.le,r.le⟩,⟨by nlinarith [mul_le_mul_of_nonneg_left v hp.le],
      by nlinarith [mul_le_mul_of_nonneg_left w hp.le]⟩⟩
  let C := (planeHeightCoordinates.toOpenPartialHomeomorph.trans
      (P.prod (OpenPartialHomeomorph.refl ℝ))).trans planeHeightCoordinates.symm.toOpenPartialHomeomorph
  refine ⟨C,funext fun p => ?_,fun p h => ?_⟩
  · change pullPoint (B.chart (A (pullProjection p))).1 (B.chart (A (pullProjection p))).2 (p 2) = _
    rw [show A (pullProjection p)=xy B L ρ (pullProjection p) from congrFun eq _]
    rfl
  · exact ⟨⟨Set.mem_univ _,mem h,Set.mem_univ _⟩,Set.mem_univ _⟩

/-- Conjugate the normalized strand slide into the selected box in the given
diagram. It preserves height, acts on every model point in the rectangle, and
fixes the complement of a compact spatial prism at every time. -/
theorem placed_motion {ρ : ℝ} (hp : 0<ρ) (hw : ρ≤B.width) (z : ℝ) :
    ∃ H : AmbientIsotopy PullSpace,
      (∀ t p, pullProjection p ∈ normalRect →
        H.homeomorph t (spatial B L ρ p) = spatial B L ρ ((SmoothPull.motion z).homeomorph t p)) ∧
      (∀ t p, p ∉ spatial B L ρ '' normalPrism z → H.homeomorph t p=p) ∧
      IsCompact (spatial B L ρ '' normalPrism z) := by
  obtain ⟨C,eq,inC⟩ := spatial_chart B L hp hw
  have inside : normalPrism z ⊆ C.source := fun p h => inC p (normal_mem.mp h).1
  have compact : IsCompact (normalPrism z) := isCompact_Icc
  let H := CompactChartMotion.transplant C (SmoothPull.motion z) (normalPrism z) compact inside (normal_supported z)
  refine ⟨H,fun t p h => ?_,fun t p h => ?_,?_⟩
  · rw [←eq]
    exact CompactChartMotion.transplant_on _ _ _ _ _ _ t (inC p h)
  · rw [←eq] at h
    exact CompactChartMotion.transplant_off _ _ _ _ _ _ t h
  · rw [←eq]
    exact compact.image_of_continuousOn (C.continuousOn.mono inside)

end
end KnotRemanence.Oriented.EdgeStrip.Selected
