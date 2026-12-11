import DiskExteriorChart
import CollaredHalfPlane
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology OnePoint
noncomputable section

/-- The stationary portion of both shadows agrees inside the same round disk.
Where the connector arcs differ, they lie in its exterior. The origin is an unused boundary point
of the disk with center (r,0) and radius r. -/
structure DiskAligned {A : Type*} (L : DescendingOutsideIntervals A)
    (r : ℝ) (p q : ℝ → ProjectionPlane) : Prop where
  core : ∀ t, (∀ j, t ∉ Ioo (L.left j) (L.right j)) → p t = q t ∧ diskPower r (p t) ≤ 0
  exterior : ∀ j t, t ∈ Ioo (L.left j) (L.right j) → p t = q t ∨ 0 < diskPower r (p t) ∧ 0 < diskPower r (q t)
  pole : ∀ t, 0 < normSquare (p t) ∧ 0 < normSquare (q t)

theorem DiskAligned.straighten {A : Type*} {L : DescendingOutsideIntervals A} {r : ℝ}
    {p q : ℝ → ProjectionPlane} (h : DiskAligned L r p q) (hr : 0<r) :
    CollaredHalfPlane L (diskChart r ∘ p) (diskChart r ∘ q) := by
  refine ⟨fun t ht => ?_,fun j t ht => ?_⟩
  · obtain ⟨eq,inside⟩ := h.core t ht
    have a := (h.pole t).1
    refine ⟨congrArg (diskChart r) eq,?_⟩
    change (diskChart r (p t)).1 ≤ 0
    rw [diskChart_first hr a]; exact div_nonpos_of_nonpos_of_nonneg inside (by positivity)
  · rcases h.exterior j t ht with eq|⟨a,b⟩
    · exact Or.inl (congrArg (diskChart r) eq)
    · right
      obtain ⟨n,m⟩ := h.pole t
      change 0 < (diskChart r (p t)).1 ∧ 0 < (diskChart r (q t)).1
      rw [diskChart_first hr n,diskChart_first hr m]
      constructor <;> positivity

private theorem bounds {K : Set ℝ} (compact : IsCompact K) (ne : K.Nonempty)
    {p q : ℝ → ProjectionPlane} {z : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hz : Continuous z)
    (pole : ∀ t, 0 < normSquare (p t) ∧ 0 < normSquare (q t)) :
    ∃ ε C : ℝ, 0<ε ∧ ∀ t ∈ K, (ε ≤ normSquare (p t) ∧ ε ≤ normSquare (q t)) ∧
      (normSquare (p t)*(z t)^2 ≤ C^2 ∧ normSquare (q t)*(z t)^2 ≤ C^2) := by
  let low t := min (normSquare (p t)) (normSquare (q t))
  let high t := max (normSquare (p t)*(z t)^2) (normSquare (q t)*(z t)^2)
  obtain ⟨a,ha,amin⟩ := compact.exists_isMinOn ne
    (show Continuous low from (norm_cont.comp hp).min (norm_cont.comp hq)).continuousOn
  obtain ⟨b,hb,bmax⟩ := compact.exists_isMaxOn ne
    (show Continuous high from ((norm_cont.comp hp).mul (hz.pow 2)).max
      ((norm_cont.comp hq).mul (hz.pow 2))).continuousOn
  let C := max 1 (high b)
  have cb : high b ≤ C := le_max_right _ _
  have cc : 1 ≤ C := le_max_left _ _
  have up : high b ≤ C^2 := cb.trans (by nlinarith [mul_nonneg (zero_le_one.trans cc) (sub_nonneg.mpr cc)])
  refine ⟨low a,C,lt_min (pole a).1 (pole a).2,fun t ht => ?_⟩
  exact ⟨⟨(amin ht).trans (min_le_left _ _),(amin ht).trans (min_le_right _ _)⟩,
    ⟨(le_max_left _ _).trans ((bmax ht).trans up),(le_max_right _ _).trans ((bmax ht).trans up)⟩⟩

/-- Exterior arcs may wind arbitrarily around the fixed disk. Once the two core
parametrizations agree inside the disk and the exterior arcs have separate
decreasing height intervals, their lifts on every compact parameter window
are ambient-isotopic in ordinary three-space. -/
theorem compare_on_compact {A : Type*} [Fintype A] {L : DescendingOutsideIntervals A}
    {p q : ℝ → ProjectionPlane} {z : ℝ → ℝ} {r : ℝ} (hr : 0<r)
    (disk : DiskAligned L r p q) (hp : Continuous p) (hq : Continuous q) (hz : Continuous z)
    (clock : ∀ t ∈ L.outside, z t = -t) (above : ∀ j, 0 ≤ L.left j)
    {K : Set ℝ} (compact : IsCompact K) :
    ∃ H : AmbientIsotopy PullSpace, ∀ t ∈ K,
      H.homeomorph 1 (pullPoint (p t).1 (p t).2 (z t)) = pullPoint (q t).1 (q t).2 (z t) := by
  rcases K.eq_empty_or_nonempty with rfl|ne
  · exact ⟨AmbientIsotopy.refl _,fun _ h => h.elim⟩
  obtain ⟨ε,C,ep,bc⟩ := bounds compact ne hp hq hz disk.pole
  let F := diskMotion ε C r ep
  obtain ⟨G,pole,track⟩ := collared_with_point (disk.straighten hr)
    (diskChart_cont hp r fun t => (disk.pole t).1) (diskChart_cont hq r fun t => (disk.pole t).2)
    z clock (diskChartPole r) (by
      intro j h
      have hh : (0:ℝ) < -L.left j := h.2
      linarith [above j])
  let M := (F.trans G.onePoint).trans F.symm
  have fixed : M.homeomorph 1 ∞ = ∞ := by
    apply (F.homeomorph 1).injective
    change F.homeomorph 1 ((F.homeomorph 1).symm (G.onePoint.homeomorph 1 (F.homeomorph 1 ∞))) = _
    rw [Homeomorph.apply_symm_apply,diskMotion_infty ep C r]
    exact congrArg (fun x : PullSpace => (x : OnePoint PullSpace)) pole
  let k (a : ℝ → ProjectionPlane) (s : K) := pullPoint (a s.val).1 (a s.val).2 (z s.val)
  have movement (s : K) : M.homeomorph 1 (k p s : OnePoint PullSpace) = (k q s : OnePoint PullSpace) := by
    obtain ⟨⟨ap,aq⟩,cp,cq⟩ := bc _ s.property
    apply (F.homeomorph 1).injective
    change F.homeomorph 1 ((F.homeomorph 1).symm (G.onePoint.homeomorph 1
      (F.homeomorph 1 (pullPoint _ _ _ : OnePoint PullSpace)))) = F.homeomorph 1 (pullPoint _ _ _ : OnePoint PullSpace)
    rw [Homeomorph.apply_symm_apply,diskMotion_apply ep _ _ ap cp,diskMotion_apply ep _ _ aq cq]
    exact congrArg (fun x : PullSpace => (x : OnePoint PullSpace)) (track s.val)
  obtain ⟨H,endp⟩ := ClosureComparison.euclidean_of_endpoint_fixed M fixed movement
  exact ⟨H,fun t ht => endp ⟨t,ht⟩⟩

#print axioms compare_on_compact
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
