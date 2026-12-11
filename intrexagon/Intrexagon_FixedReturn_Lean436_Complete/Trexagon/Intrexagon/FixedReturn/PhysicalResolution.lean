import Intrexagon.FixedReturn.ProjectedCrossing
import Intrexagon.FixedReturn.AdvancingChord
import Intrexagon.FixedReturn.GraphFamilyMotion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Physical normal resolutions of an advancing chord

A normal direction is chosen from the actual plane functional.  Its scalar
product with every direction in that plane vanishes, so moving in this
direction preserves the private chord-height coordinate.  Projected crossing
fractions are constructed analytically in this direction.
-/

namespace Trefoil.FixedReturn
open Set Filter
open scoped Topology InnerProductSpace
open private independent_three from GoodPlaneExtraction
noncomputable section

/-- The normalized Riesz vector of a nonzero plane functional is transverse
to the plane and perpendicular to every direction in it. -/
theorem exists_normal_direction (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0) :
    ∃ N : Space, H N = 1 ∧ ∀ U : Space, H U = 0 → ⟪U, N⟫_ℝ = 0 := by
  let n : Space := (InnerProductSpace.toDual ℝ Space).symm H
  have dual (x : Space) : ⟪n, x⟫_ℝ = H x :=
    InnerProductSpace.toDual_symm_apply
  have nz : n ≠ 0 := by
    intro hn
    apply nonzero
    ext x
    simpa [hn] using (dual x).symm
  have positive : 0 < H n := by
    rw [← dual n]
    exact real_inner_self_pos.mpr nz
  refine ⟨(H n)⁻¹ • n, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ positive.ne']
  · intro U hU
    rw [inner_smul_right, real_inner_comm n U, dual, hU, mul_zero]

/-- Analytic projected fractions in any prescribed transverse direction.
The construction uses the coordinate duals of the independent frame; the
functions and their regularity are conclusions. -/
theorem analytic_projected_crossing_direction
    (curve : ℝ → Space) {A C F V : Space} {d₀ u₀ v₀ : ℝ}
    (analyticCurve : AnalyticAt ℝ curve d₀)
    (trans : LinearIndependent ℝ ![V, curve d₀ - C, F - A])
    (hu : u₀ ∈ Ioo (0 : ℝ) 1) (hv : v₀ ∈ Ioo (0 : ℝ) 1)
    (cross : edge C (curve d₀) u₀ = edge A F v₀) :
    ∃ lam mu separation : ℝ → ℝ,
      AnalyticAt ℝ lam d₀ ∧ AnalyticAt ℝ mu d₀ ∧ AnalyticAt ℝ separation d₀ ∧
      lam d₀ = u₀ ∧ mu d₀ = v₀ ∧ separation d₀ = 0 ∧
      ∀ᶠ s in 𝓝 d₀,
        lam s ∈ Ioo (0 : ℝ) 1 ∧ mu s ∈ Ioo (0 : ℝ) 1 ∧
        edge C (curve s) (lam s) - edge A F (mu s) = separation s • V ∧
        ∀ l m z : ℝ,
          edge C (curve s) l - edge A F m = z • V →
          l = lam s ∧ m = mu s ∧ z = separation s := by
  let U := curve d₀ - C
  let W := F - A
  let axes : Fin 3 → Space := ![V, U, W]
  let M := basisOfLinearIndependentOfCardEqFinrank trans
    (by simp : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (M : Fin 3 → Space) = axes :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (M.coord i)
  have coeff (i j : Fin 3) : N i (axes j) = if j = i then 1 else 0 := by
    rw [← bv]
    simp [N, Module.Basis.coord_apply, Finsupp.single_apply]
  have decomp (x : Space) : N 0 x • V + N 1 x • U + N 2 x • W = x := by
    have h := M.sum_repr x
    rw [Fin.sum_univ_three] at h
    change N 0 x • M 0 + N 1 x • M 1 + N 2 x • M 2 = x at h
    simpa only [congrFun bv 0, congrFun bv 1, congrFun bv 2] using! h
  let X (s : ℝ) := curve s - C
  let g (i : Fin 3) (s : ℝ) := N i (X s)
  have atBase (i : Fin 3) : g i d₀ = if (1 : Fin 3) = i then 1 else 0 := by
    simpa [g, X, axes, U] using! coeff i 1
  have one : g 1 d₀ = 1 := by simp [atBase]
  have zero₂ : g 2 d₀ = 0 := by norm_num [atBase]
  have zero₀ : g 0 d₀ = 0 := by norm_num [atBase]
  have analytic (i : Fin 3) : AnalyticAt ℝ (g i) d₀ :=
    ((N i).analyticAt _).comp (analyticCurve.sub analyticAt_const)
  let lam (s : ℝ) := u₀ / g 1 s
  let mu (s : ℝ) := v₀ + lam s * g 2 s
  let separation (s : ℝ) := lam s * g 0 s
  have nz₀ : g 1 d₀ ≠ 0 := one.trans_ne one_ne_zero
  have al : AnalyticAt ℝ lam d₀ := analyticAt_const.div (analytic 1) nz₀
  have am : AnalyticAt ℝ mu d₀ := analyticAt_const.add (al.mul (analytic 2))
  have az : AnalyticAt ℝ separation d₀ := al.mul (analytic 0)
  have lv : lam d₀ = u₀ := by simp [lam, one]
  have mv : mu d₀ = v₀ := by simp [mu, zero₂]
  have zv : separation d₀ = 0 := by simp [separation, zero₀]
  have base : A - C = u₀ • U - v₀ • W := by
    calc
      _ = edge A F v₀ - C - v₀ • W := by unfold edge W; module
      _ = _ := by
        rw [show edge A F v₀ = edge C (curve d₀) u₀ from cross.symm]
        unfold edge U
        module
  have expr (s l m : ℝ) : edge C (curve s) l - edge A F m =
      l • X s - (u₀ • U + (m - v₀) • W) := by
    calc
      _ = l • X s - ((A - C) + m • W) := by unfold edge X W; module
      _ = _ := by rw [base]; module
  refine ⟨lam, mu, separation, al, am, az, lv, mv, zv, ?_⟩
  filter_upwards [al.continuousAt.eventually (isOpen_Ioo.mem_nhds (lv ▸ hu)),
    am.continuousAt.eventually (isOpen_Ioo.mem_nhds (mv ▸ hv)),
    (analytic 1).continuousAt.eventually_ne nz₀] with s ls ms nz
  have lu : lam s * g 1 s = u₀ := div_mul_cancel₀ _ nz
  have equation : edge C (curve s) (lam s) - edge A F (mu s) = separation s • V := by
    rw [expr]
    conv_lhs => lhs; rhs; rw [← decomp (X s)]
    change lam s • (g 0 s • V + g 1 s • U + g 2 s • W) -
      (u₀ • U + (mu s - v₀) • W) = separation s • V
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, lu]
    dsimp [mu, separation]
    module
  refine ⟨ls, ms, equation, ?_⟩
  intro l m z eq
  rw [expr] at eq
  have obs (i : Fin 3) := congrArg (N i) eq
  have obs' (i : Fin 3) :
      l * g i s - (u₀ * (if (1 : Fin 3) = i then 1 else 0) +
        (m - v₀) * (if (2 : Fin 3) = i then 1 else 0)) =
          z * (if (0 : Fin 3) = i then 1 else 0) := by
    have h := obs i
    rw [map_sub, map_smul, map_add, map_smul, map_smul, map_smul] at h
    change l * g i s - (u₀ * N i (axes 1) + (m - v₀) * N i (axes 2)) =
      z * N i (axes 0) at h
    simpa only [coeff] using! h
  have h₁ := obs' 1
  have h₂ := obs' 2
  have h₀ := obs' 0
  norm_num at h₁ h₂ h₀
  have el : l = lam s := (eq_div_iff nz).mpr (by linarith)
  refine ⟨el, ?_, ?_⟩
  · dsimp [mu]
    rw [← el]
    linarith
  · dsimp [separation]
    rw [← el]
    linarith


/-- The actual fixed-return collision has analytic projected fractions in a
genuine plane-normal direction.  This direction preserves height along the
central chord, and the separation is exactly the signed plane height. -/
theorem ChordReturnCollision.normal_projected_crossing
    {K : AnalyticKnot} {a c f d₀ : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d₀ ∧ d₀ < f ∧ f < a + 1)
    (hit : ChordReturnCollision K a c f d₀) :
    ∃ (N : Space) (lam mu separation : ℝ → ℝ),
      G.normal N = 1 ∧ ⟪K.curve d₀ - K.curve c, N⟫_ℝ = 0 ∧
      AnalyticAt ℝ lam d₀ ∧ AnalyticAt ℝ mu d₀ ∧ AnalyticAt ℝ separation d₀ ∧
      lam d₀ ∈ Ioo (0 : ℝ) 1 ∧ mu d₀ ∈ Ioo (0 : ℝ) 1 ∧ separation d₀ = 0 ∧
      ∀ᶠ s in 𝓝 d₀,
        lam s ∈ Ioo (0 : ℝ) 1 ∧ mu s ∈ Ioo (0 : ℝ) 1 ∧
        edge (K.curve c) (K.curve s) (lam s) -
          edge (K.curve a) (K.curve f) (mu s) = separation s • N ∧
        chordHeight G c lam s = separation s ∧
        ∀ l m z : ℝ,
          edge (K.curve c) (K.curve s) l - edge (K.curve a) (K.curve f) m = z • N →
          l = lam s ∧ m = mu s ∧ z = separation s := by
  obtain ⟨N, normalN, perp⟩ := exists_normal_direction G.normal G.normal_ne_zero
  have hd := hit.mem_plane hc
  have hU : G.normal (K.curve d₀ - K.curve c) = 0 := by simp [hd, hc]
  have hW : G.normal (K.curve f - K.curve a) = 0 := by simp [G.right_hit, G.left_hit]
  have trans : LinearIndependent ℝ ![N, K.curve d₀ - K.curve c, K.curve f - K.curve a] :=
    independent_three (normalN.trans_ne one_ne_zero) hU hW (hit.independent_directions hc order)
  obtain ⟨u₀, hu, v₀, hv, cross⟩ := hit
  obtain ⟨lam, mu, separation, al, am, az, lv, mv, zv, near⟩ :=
    analytic_projected_crossing_direction K.curve (K.analytic d₀ trivial) trans hu hv cross
  refine ⟨N, lam, mu, separation, normalN, perp _ hU, al, am, az,
    lv ▸ hu, mv ▸ hv, zv, ?_⟩
  filter_upwards [near] with s hs
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_, hs.2.2.2⟩
  have eq := congrArg G.normal hs.2.2.1
  have returnHeight : G.normal (edge (K.curve a) (K.curve f) (mu s)) = G.level := by
    simp only [edge, map_add, map_smul, smul_eq_mul, G.left_hit, G.right_hit]
    ring
  simpa only [chordHeight, map_sub, map_smul, smul_eq_mul, returnHeight,
    normalN, mul_one] using eq

/-- The explicit repair adds only normal displacement.  The scalar `z`
is the projected normal separation, and `χ` is a spatial bump profile. -/
def normalRepair (g : ℝ → Space) (c dstar : ℝ) (z χ : ℝ → ℝ)
    (N : Space) (s x : ℝ) : Space :=
  advancingChord g c s x + ((z dstar - z s) * χ x) • N

@[simp] theorem normalRepair_initial (g : ℝ → Space) (c dstar : ℝ)
    (z χ : ℝ → ℝ) (N : Space) (x : ℝ) :
    normalRepair g c dstar z χ N dstar x = advancingChord g c dstar x := by
  simp [normalRepair]

theorem normalRepair_central (g : ℝ → Space) (c dstar : ℝ)
    (z χ : ℝ → ℝ) (N : Space) {d₀ : ℝ} (central : z d₀ = 0) (x : ℝ) :
    normalRepair g c dstar z χ N d₀ x =
      advancingChord g c d₀ x + (z dstar * χ x) • N := by
  simp [normalRepair, central]

/-- The bump is literally absent at every zero of the chosen profile. -/
theorem normalRepair_off_support (g : ℝ → Space) (c dstar : ℝ)
    (z χ : ℝ → ℝ) (N : Space) (s : ℝ) {x : ℝ} (zero : χ x = 0) :
    normalRepair g c dstar z χ N s x = advancingChord g c s x := by
  simp [normalRepair, zero]

/-- The repaired curve retains the exact height coordinate. -/
theorem normalRepair_height (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {c e dstar s x : ℝ} (z χ : ℝ → ℝ) {N : Space}
    (horizontal : p N = 0) (cs : c ≤ s) (se : s ≤ e) (hx : x ∈ Icc c e)
    (height : ∀ y ∈ Icc c e, p (g y) = y) :
    p (normalRepair g c dstar z χ N s x) = x := by
  simp only [normalRepair, map_add, map_smul, horizontal, smul_zero, add_zero]
  exact advancingChord_height g p cs se hx height

/-- The repaired graph has no self-intersection on the source window. -/
theorem normalRepair_injOn (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {c e dstar s : ℝ} (z χ : ℝ → ℝ) {N : Space}
    (horizontal : p N = 0) (cs : c ≤ s) (se : s ≤ e)
    (height : ∀ y ∈ Icc c e, p (g y) = y) :
    InjOn (normalRepair g c dstar z χ N s) (Icc c e) := by
  intro x hx y hy eq
  have h := congrArg p eq
  simpa only [normalRepair_height g p z χ horizontal cs se hx height,
    normalRepair_height g p z χ horizontal cs se hy height] using h

/-- At the unique projected crossing, the repaired signed displacement is
exactly the starting displacement, independently of the moving endpoint. -/
theorem normalRepair_preserves_separation
    (g : ℝ → Space) {A C F N : Space} {c s dstar lam mu : ℝ}
    (z χ : ℝ → ℝ) (cvalue : g c = C) (cs : c < s)
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (projection : edge C (g s) lam - edge A F mu = z s • N)
    (plateau : χ (c + lam * (s - c)) = 1) :
    normalRepair g c dstar z χ N s (c + lam * (s - c)) - edge A F mu =
      z dstar • N := by
  have cx : c ≤ c + lam * (s - c) := by nlinarith [hlam.1, cs]
  have xs : c + lam * (s - c) ≤ s := by nlinarith [hlam.2, cs]
  have fraction : (c + lam * (s - c) - c) / (s - c) = lam := by
    field_simp [sub_ne_zero.mpr cs.ne']
    ring
  rw [normalRepair, advancingChord_on_prefix g cx xs, fraction, cvalue, plateau, mul_one]
  calc
    edge C (g s) lam + (z dstar - z s) • N - edge A F mu =
        (edge C (g s) lam - edge A F mu) + (z dstar - z s) • N := by abel
    _ = z dstar • N := by rw [projection]; module

/-- A nonzero starting separation prevents the repaired chord from meeting
the return.  The retained original suffix is handled separately by its
literal absence of bump and its original clearance. -/
theorem normalRepair_avoids_return
    (g : ℝ → Space) {A F N : Space} {c e s dstar lam : ℝ} (z χ : ℝ → ℝ)
    (cs : c < s) (_se : s ≤ e) (nonzero : z dstar ≠ 0)
    (unique : ∀ l m w : ℝ,
      edge (g c) (g s) l - edge A F m = w • N → l = lam ∧ w = z s)
    (plateau : χ (c + lam * (s - c)) = 1)
    (suffixZero : ∀ x ∈ Icc s e, χ x = 0)
    (suffixClear : ∀ x ∈ Icc s e, g x ∉ edge A F '' Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc c e, normalRepair g c dstar z χ N s x ∉ edge A F '' Icc (0 : ℝ) 1 := by
  intro x hx hit
  by_cases xs : x ≤ s
  · obtain ⟨m, _, eq⟩ := hit
    have equation : edge (g c) (g s) ((x - c) / (s - c)) - edge A F m =
        (-((z dstar - z s) * χ x)) • N := by
      have h := eq.symm
      rw [normalRepair, advancingChord_on_prefix g hx.1 xs] at h
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
    obtain ⟨frac, sep⟩ := unique _ _ _ equation
    have pos : s - c ≠ 0 := sub_ne_zero.mpr cs.ne'
    have atCrossing : x = c + lam * (s - c) := by
      have h := (div_eq_iff pos).mp frac
      linarith
    have one : χ x = 1 := by rw [atCrossing]; exact plateau
    apply nonzero
    rw [one, mul_one] at sep
    linarith
  · have sx : s ≤ x := (lt_of_not_ge xs).le
    apply suffixClear x ⟨sx, hx.2⟩
    rw [normalRepair_off_support g c dstar z χ N s (suffixZero x ⟨sx, hx.2⟩),
      advancingChord_after_cut g c sx] at hit
    exact hit

/-- The explicit normal repair carries a nearby advancing-chord state to the
bumped central state by a genuine ambient isotopy.  The fixed return and the
remote closed set are fixed pointwise throughout, as are both outside height
half-spaces.  Continuity of the repaired family is derived from its formula.

The remaining geometric inputs are local projected-crossing uniqueness,
a plateau profile supported before the moving endpoint, original suffix
clearance, and clearance from the specified remote set. -/
theorem normalRepair_ambient
    (g : ℝ → Space) (p : Space →L[ℝ] ℝ) {A F N : Space}
    {c e dstar d₀ : ℝ} (z χ lam : ℝ → ℝ)
    (window : ∀ s ∈ uIcc dstar d₀, c < s ∧ s ≤ e)
    (cg : ContinuousOn g (Icc c e)) (dg : DifferentiableAt ℝ g c)
    (cz : ContinuousOn z (uIcc dstar d₀)) (cχ : ContinuousOn χ (Icc c e))
    (height : ∀ x ∈ Icc c e, p (g x) = x) (horizontal : p N = 0)
    (χc : χ c = 0) (χe : χ e = 0)
    (central : z d₀ = 0) (nonzero : z dstar ≠ 0)
    (unique : ∀ s ∈ uIcc dstar d₀, ∀ l m w : ℝ,
      edge (g c) (g s) l - edge A F m = w • N → l = lam s ∧ w = z s)
    (plateau : ∀ s ∈ uIcc dstar d₀, χ (c + lam s * (s - c)) = 1)
    (suffixZero : ∀ s ∈ uIcc dstar d₀, ∀ x ∈ Icc s e, χ x = 0)
    (suffixClear : ∀ s ∈ uIcc dstar d₀, ∀ x ∈ Icc s e,
      g x ∉ edge A F '' Icc (0 : ℝ) 1)
    (R : Set Space) (closedR : IsClosed R)
    (remoteClear : ∀ s ∈ uIcc dstar d₀, ∀ x ∈ Icc c e,
      normalRepair g c dstar z χ N s x ∉ R) :
    AmbientIsotopicFixing
      ((R ∪ edge A F '' Icc (0 : ℝ) 1) ∪ {y : Space | p y ≤ c ∨ e ≤ p y})
      (advancingChord g c dstar '' Icc c e)
      ((fun x => advancingChord g c d₀ x + (z dstar * χ x) • N) '' Icc c e) := by
  let d (t : Time) : ℝ := (1 - (t : ℝ)) * dstar + (t : ℝ) * d₀
  have continuousD : Continuous d := by dsimp [d]; fun_prop
  have inPath (t : Time) : d t ∈ uIcc dstar d₀ := by
    have h := (convex_uIcc dstar d₀ : Convex ℝ (uIcc dstar d₀))
      left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr t.property.2) t.property.1
      (sub_add_cancel 1 (t : ℝ))
    simpa only [smul_eq_mul] using h
  have windowD (t : Time) := window (d t) (inPath t)
  have ce : c ≤ e := (windowD 0).1.le.trans (windowD 0).2
  let ds (t : Time) : Icc c e := ⟨d t, ⟨(windowD t).1.le, (windowD t).2⟩⟩
  have continuousDs : Continuous ds := continuousD.subtype_mk _
  have continuousZ : Continuous (fun t : Time => z (d t)) :=
    cz.domRestrict.comp (continuousD.subtype_mk inPath)
  have continuousχ : Continuous (fun x : Icc c e => χ x) := cχ.domRestrict
  let curve (t : Time) (x : Icc c e) := normalRepair g c dstar z χ N (d t) x
  have continuousCurve : Continuous (fun tx : Time × Icc c e => curve tx.1 tx.2) := by
    have chord := (advancingChord_joint_continuous cg dg).comp
      ((continuousDs.comp continuous_fst).prodMk continuous_snd)
    have bump := ((((continuous_const (y := z dstar)).sub continuousZ).comp continuous_fst).mul
      (continuousχ.comp continuous_snd)).smul (continuous_const (y := N))
    exact chord.add bump
  have graphHeight (t : Time) (x : Icc c e) : p (curve t x) = (x : ℝ) :=
    normalRepair_height g p z χ horizontal (windowD t).1.le (windowD t).2 x.property height
  have left (t : Time) : curve t ⟨c, left_mem_Icc.mpr ce⟩ = g c := by
    simp [curve, normalRepair, χc]
  have right (t : Time) : curve t ⟨e, right_mem_Icc.mpr ce⟩ = g e := by
    change normalRepair g c dstar z χ N (d t) e = g e
    rw [normalRepair_off_support g c dstar z χ N _ χe,
      advancingChord_after_cut g c (windowD t).2]
  have ends (t : Time) :
      curve t ⟨c, left_mem_Icc.mpr ce⟩ = curve 0 ⟨c, left_mem_Icc.mpr ce⟩ ∧
      curve t ⟨e, right_mem_Icc.mpr ce⟩ = curve 0 ⟨e, right_mem_Icc.mpr ce⟩ :=
    ⟨(left t).trans (left 0).symm, (right t).trans (right 0).symm⟩
  have closedReturn : IsClosed (edge A F '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (show Continuous (edge A F) by unfold edge; fun_prop)).isClosed
  have clear (t : Time) (x : Icc c e) :
      curve t x ∉ R ∪ edge A F '' Icc (0 : ℝ) 1 := by
    rintro (remote | ret)
    · exact remoteClear (d t) (inPath t) x x.property remote
    · exact normalRepair_avoids_return g z χ (windowD t).1 (windowD t).2 nonzero
        (unique (d t) (inPath t)) (plateau (d t) (inPath t))
        (suffixZero (d t) (inPath t)) (suffixClear (d t) (inPath t)) x x.property ret
  have motion := height_graph_family_ambient ce p curve continuousCurve graphHeight ends
    (R ∪ edge A F '' Icc (0 : ℝ) 1) (closedR.union closedReturn) clear
  have rangeEq (f : ℝ → Space) :
      range (fun x : Icc c e => f x) = f '' Icc c e := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have first : curve 0 = fun x : Icc c e => advancingChord g c dstar x := by
    funext x
    simp [curve, d]
  have last : curve 1 = fun x : Icc c e =>
      advancingChord g c d₀ x + (z dstar * χ x) • N := by
    funext x
    simpa [curve, d] using normalRepair_central g c dstar z χ N central x
  rw [first, last, rangeEq (advancingChord g c dstar),
    rangeEq (fun x => advancingChord g c d₀ x + (z dstar * χ x) • N)] at motion
  exact motion

/-- A concrete continuous plateau with support in `(l,r)`. -/
def resolutionProfile (l m n r x : ℝ) : ℝ :=
  min 1 (max 0 ((x - l) / (m - l))) * min 1 (max 0 ((r - x) / (r - n)))

theorem resolutionProfile_continuous (l m n r : ℝ) :
    Continuous (resolutionProfile l m n r) := by
  unfold resolutionProfile
  fun_prop

theorem resolutionProfile_one {l m n r x : ℝ} (lm : l < m) (nr : n < r)
    (hx : x ∈ Icc m n) : resolutionProfile l m n r x = 1 := by
  have first : 1 ≤ (x - l) / (m - l) := (le_div_iff₀ (sub_pos.mpr lm)).mpr (by linarith [hx.1])
  have last : 1 ≤ (r - x) / (r - n) := (le_div_iff₀ (sub_pos.mpr nr)).mpr (by linarith [hx.2])
  simp only [resolutionProfile, max_eq_right (zero_le_one.trans first),
    max_eq_right (zero_le_one.trans last), min_eq_left first, min_eq_left last, one_mul]

theorem resolutionProfile_zero {l m n r x : ℝ} (lm : l < m) (nr : n < r)
    (outside : x ≤ l ∨ r ≤ x) : resolutionProfile l m n r x = 0 := by
  rcases outside with low | high
  · have nonpos : (x - l) / (m - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr low) (sub_nonneg.mpr lm.le)
    simp [resolutionProfile, max_eq_left nonpos]
  · have nonpos : (r - x) / (r - n) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr high) (sub_nonneg.mpr nr.le)
    simp [resolutionProfile, max_eq_left nonpos]

/-- A single spatial profile equals one at all nearby projected crossings,
vanishes at the fixed left endpoint, and vanishes on every nearby retained
suffix.  Its existence follows from the strictly interior crossing fraction. -/
theorem exists_resolution_profile {c d₀ : ℝ} (cd : c < d₀)
    {lam : ℝ → ℝ} (continuousLam : ContinuousAt lam d₀)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ c = 0 ∧
      ∀ᶠ s in 𝓝 d₀,
        χ (c + lam s * (s - c)) = 1 ∧ ∀ x : ℝ, s ≤ x → χ x = 0 := by
  let v := c + lam d₀ * (d₀ - c)
  have cv : c < v := by dsimp [v]; nlinarith [interior.1, cd]
  have vd : v < d₀ := by dsimp [v]; nlinarith [interior.2, cd]
  obtain ⟨l, cl, lv⟩ := exists_between cv
  obtain ⟨m, lm, mv⟩ := exists_between lv
  obtain ⟨r, vr, rd⟩ := exists_between vd
  obtain ⟨n, vn, nr⟩ := exists_between vr
  let χ := resolutionProfile l m n r
  have continuousCrossing : ContinuousAt (fun s => c + lam s * (s - c)) d₀ :=
    continuousAt_const.add (continuousLam.mul (continuousAt_id.sub continuousAt_const))
  refine ⟨χ, resolutionProfile_continuous l m n r,
    resolutionProfile_zero lm nr (.inl cl.le), ?_⟩
  filter_upwards [continuousCrossing.eventually (Ioo_mem_nhds mv vn),
    (Ioi_mem_nhds rd)] with s hs rs
  refine ⟨resolutionProfile_one lm nr ⟨hs.1.le, hs.2.le⟩, ?_⟩
  intro x sx
  exact resolutionProfile_zero lm nr (.inr (rs.le.trans sx))

/-- Compact central clearance persists for the two-parameter repaired family.
Only continuity of the original graph, the scalar separation, and the chosen
profile is used.  No clearance premise for the repaired family is required. -/
theorem normalRepair_nearby_clearance
    (g : ℝ → Space) {c e d₀ : ℝ} (z χ : ℝ → ℝ) (N : Space)
    (inside : d₀ ∈ Ioo c e) (cg : ContinuousOn g (Icc c e))
    (dg : DifferentiableAt ℝ g c) (cz : ContinuousAt z d₀)
    (cχ : ContinuousOn χ (Icc c e))
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : ∀ x ∈ Icc c e, advancingChord g c d₀ x ∉ R) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (d₀, d₀),
      ∀ x ∈ Icc c e, normalRepair g c w.1 z χ N w.2 x ∉ R := by
  have ce : c ≤ e := (inside.1.trans inside.2).le
  let clip := projIcc c e ce
  have cc : Continuous clip := (LipschitzWith.projIcc ce).continuous
  have clipBase : ((clip d₀ : Icc c e) : ℝ) = d₀ := by
    simp [clip, projIcc_of_mem ce ⟨inside.1.le, inside.2.le⟩]
  have continuousZclip : ContinuousAt (fun s : ℝ => z (clip s)) d₀ := by
    have atClip : ContinuousAt z ((clip d₀ : Icc c e) : ℝ) := by rw [clipBase]; exact cz
    exact atClip.comp (f := fun s : ℝ => (clip s : ℝ))
      (continuous_subtype_val.comp cc).continuousAt
  let family (w : ℝ × ℝ) (x : Icc c e) := normalRepair g c w.1 z χ N (clip w.2) x
  have joint (x : Icc c e) :
      ContinuousAt (fun v : (ℝ × ℝ) × Icc c e => family v.1 v.2) ((d₀, d₀), x) := by
    have chord : Continuous (fun v : (ℝ × ℝ) × Icc c e =>
        advancingChord g c (clip v.1.2) v.2) :=
      (advancingChord_joint_continuous cg dg).comp
        ((cc.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    have firstZ : ContinuousAt (fun v : (ℝ × ℝ) × Icc c e => z v.1.1) ((d₀,d₀),x) :=
      cz.comp (continuous_fst.comp continuous_fst).continuousAt
    have secondZ : ContinuousAt (fun v : (ℝ × ℝ) × Icc c e => z (clip v.1.2)) ((d₀,d₀),x) :=
      continuousZclip.comp (g := fun s : ℝ => z (clip s))
        (f := fun v : (ℝ × ℝ) × Icc c e => v.1.2)
        (continuous_snd.comp continuous_fst).continuousAt
    have profile : Continuous (fun v : (ℝ × ℝ) × Icc c e => χ v.2) :=
      cχ.domRestrict.comp continuous_snd
    exact chord.continuousAt.add
      (((firstZ.sub secondZ).mul profile.continuousAt).smul continuousAt_const)
  have atBase (x : Icc c e) : family (d₀,d₀) x ∉ R := by
    simpa only [family, clipBase, normalRepair_initial] using centralClear x x.property
  have all := (isCompact_univ : IsCompact (univ : Set (Icc c e))).eventually_forall_of_forall_eventually
    (x₀ := (d₀,d₀)) (P := fun w x => family w x ∉ R)
    (fun x _ => (joint x).eventually (closedR.isOpen_compl.mem_nhds (atBase x)))
  have inWindow : ∀ᶠ w : ℝ × ℝ in 𝓝 (d₀,d₀), w.2 ∈ Icc c e :=
    (continuous_snd.tendsto (d₀,d₀)).eventually
      (mem_of_superset (Ioo_mem_nhds inside.1 inside.2) Ioo_subset_Icc_self)
  filter_upwards [all, inWindow] with w hw hwWindow
  intro x hx
  have h := hw ⟨x,hx⟩ trivial
  have clipW : ((clip w.2 : Icc c e) : ℝ) = w.2 := by
    simp [clip, projIcc_of_mem ce hwWindow]
  simpa only [family, clipW] using h

/-- The local physical-resolution bridge with only central geometric
clearance.  The bump profile and all nearby repaired-family clearance are
constructed.  Scalar regularity and projected uniqueness are supplied by
`analytic_projected_crossing_direction` or by the actual-knot normal theorem. -/
theorem normalRepair_nearby_ambient
    (g : ℝ → Space) (p : Space →L[ℝ] ℝ) {A F N : Space}
    {c e d₀ : ℝ} {z lam : ℝ → ℝ}
    (inside : d₀ ∈ Ioo c e) (cg : ContinuousOn g (Icc c e))
    (dg : DifferentiableAt ℝ g c) (height : ∀ x ∈ Icc c e, p (g x) = x)
    (horizontal : p N = 0) (continuousLam : ContinuousAt lam d₀)
    (continuousZ : ∀ᶠ s in 𝓝 d₀, ContinuousAt z s)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1)
    (central : z d₀ = 0)
    (unique : ∀ᶠ s in 𝓝 d₀, ∀ l m w : ℝ,
      edge (g c) (g s) l - edge A F m = w • N → l = lam s ∧ w = z s)
    (originalClear : ∀ x ∈ Icc c e, g x ∉ edge A F '' Icc (0 : ℝ) 1)
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : ∀ x ∈ Icc c e, advancingChord g c d₀ x ∉ R) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ c = 0 ∧ χ e = 0 ∧
      ∀ᶠ dstar in 𝓝 d₀, z dstar ≠ 0 →
        AmbientIsotopicFixing
          ((R ∪ edge A F '' Icc (0 : ℝ) 1) ∪ {y : Space | p y ≤ c ∨ e ≤ p y})
          (advancingChord g c dstar '' Icc c e)
          ((fun x => advancingChord g c d₀ x + (z dstar * χ x) • N) '' Icc c e) := by
  obtain ⟨χ, cχ, χc, profile⟩ := exists_resolution_profile inside.1 continuousLam interior
  have χe : χ e = 0 := profile.self_of_nhds.2 e inside.2.le
  have nearClear := normalRepair_nearby_clearance g z χ N inside cg dg continuousZ.self_of_nhds
    cχ.continuousOn R closedR centralClear
  obtain ⟨U, hU, V, hV, clearUV⟩ := mem_nhds_prod_iff.mp nearClear
  have good : ∀ᶠ s in 𝓝 d₀,
      s ∈ U ∩ V ∧ s ∈ Ioo c e ∧ ContinuousAt z s ∧
      (χ (c + lam s * (s - c)) = 1 ∧ ∀ x : ℝ, s ≤ x → χ x = 0) ∧
      (∀ l m w : ℝ, edge (g c) (g s) l - edge A F m = w • N →
        l = lam s ∧ w = z s) := by
    filter_upwards [hU, hV, Ioo_mem_nhds inside.1 inside.2,
      continuousZ, profile, unique] with s su sv sw sz sp sq
    exact ⟨⟨su,sv⟩, sw, sz, sp, sq⟩
  obtain ⟨lo, hi, centralIn, goodOn⟩ := good.exists_Ioo_subset
  refine ⟨χ, cχ, χc, χe, ?_⟩
  filter_upwards [Ioo_mem_nhds centralIn.1 centralIn.2] with dstar starIn
  intro nonzero
  have pathIn : uIcc dstar d₀ ⊆ Ioo lo hi :=
    ordConnected_Ioo.uIcc_subset starIn centralIn
  have window (s : ℝ) (hs : s ∈ uIcc dstar d₀) : c < s ∧ s ≤ e :=
    ⟨(goodOn (pathIn hs)).2.1.1, (goodOn (pathIn hs)).2.1.2.le⟩
  have cz : ContinuousOn z (uIcc dstar d₀) :=
    fun s hs => (goodOn (pathIn hs)).2.2.1.continuousWithinAt
  refine normalRepair_ambient g p (A := A) (F := F) (N := N)
    (c := c) (e := e) (dstar := dstar) (d₀ := d₀) z χ lam window cg dg cz cχ.continuousOn
    height horizontal χc χe central nonzero ?_ ?_ ?_ ?_ R closedR ?_
  · intro s hs
    exact (goodOn (pathIn hs)).2.2.2.2
  · intro s hs
    exact (goodOn (pathIn hs)).2.2.2.1.1
  · intro s hs x hx
    exact (goodOn (pathIn hs)).2.2.2.1.2 x hx.1
  · intro s hs x hx
    exact originalClear x ⟨(window s hs).1.le.trans hx.1, hx.2⟩
  · intro s hs x hx
    have uv : (dstar, s) ∈ U ×ˢ V :=
      ⟨(goodOn starIn).1.1, (goodOn (pathIn hs)).1.2⟩
    exact clearUV uv x hx

/-- The normalized plane-normal separation has the expected nonzero
first-order coefficient at an actual original-source collision. -/
theorem normal_separation_hasDerivAt
    {K : AnalyticKnot} {a c f d₀ : ℝ} (G : AnchoredGoodCut K a f)
    (hc : G.normal (K.curve c) = G.level) (hit : ChordReturnCollision K a c f d₀)
    {N : Space} {lam mu z : ℝ → ℝ} (normalN : G.normal N = 1)
    (dlam : DifferentiableAt ℝ lam d₀)
    (projection : ∀ᶠ s in 𝓝 d₀,
      edge (K.curve c) (K.curve s) (lam s) -
        edge (K.curve a) (K.curve f) (mu s) = z s • N) :
    HasDerivAt z (lam d₀ * G.normal (deriv K.curve d₀)) d₀ := by
  have equal : z =ᶠ[𝓝 d₀] chordHeight G c lam := by
    filter_upwards [projection] with s hs
    have eq := congrArg G.normal hs
    have returnHeight : G.normal (edge (K.curve a) (K.curve f) (mu s)) = G.level := by
      simp only [edge, map_add, map_smul, smul_eq_mul, G.left_hit, G.right_hit]
      ring
    simpa only [chordHeight, map_sub, map_smul, smul_eq_mul, returnHeight,
      normalN, mul_one] using eq.symm
  exact (chordHeight_hasDerivAt G hc hit dlam).congr_of_eventuallyEq equal

/-- The actual normal separation is nonzero at every sufficiently nearby
noncentral source parameter. -/
theorem normal_separation_eventually_ne
    {K : AnalyticKnot} {a c f d₀ : ℝ} (G : AnchoredGoodCut K a f)
    (hc : G.normal (K.curve c) = G.level) (hit : ChordReturnCollision K a c f d₀)
    {N : Space} {lam mu z : ℝ → ℝ} (normalN : G.normal N = 1)
    (dlam : DifferentiableAt ℝ lam d₀) (positive : 0 < lam d₀)
    (projection : ∀ᶠ s in 𝓝 d₀,
      edge (K.curve c) (K.curve s) (lam s) -
        edge (K.curve a) (K.curve f) (mu s) = z s • N) :
    ∀ᶠ s in 𝓝 d₀, s ≠ d₀ → z s ≠ 0 := by
  have derivative := normal_separation_hasDerivAt G hc hit normalN dlam projection
  have nonzero : lam d₀ * G.normal (deriv K.curve d₀) ≠ 0 :=
    mul_ne_zero positive.ne' (G.transverse d₀ (hit.mem_plane hc))
  exact eventually_nhdsWithin_iff.mp (derivative.eventually_ne nonzero)

/-- Every value of the explicit plateau lies between zero and one. -/
theorem resolutionProfile_bounds (l m n r x : ℝ) :
    resolutionProfile l m n r x ∈ Icc (0 : ℝ) 1 := by
  have firstNonneg : 0 ≤ min 1 (max 0 ((x-l)/(m-l))) :=
    le_min zero_le_one (le_max_left _ _)
  have lastNonneg : 0 ≤ min 1 (max 0 ((r-x)/(r-n))) :=
    le_min zero_le_one (le_max_left _ _)
  refine ⟨mul_nonneg firstNonneg lastNonneg, ?_⟩
  exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) lastNonneg zero_le_one).trans
    (by norm_num)

/-- The plateau can be supported inside any prescribed open height interval
containing the central projected crossing. -/
theorem exists_resolution_profile_local {c d₀ L U : ℝ} (cd : c < d₀)
    {lam : ℝ → ℝ} (continuousLam : ContinuousAt lam d₀)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1)
    (supportWindow : c + lam d₀ * (d₀ - c) ∈ Ioo L U) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ c = 0 ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ Function.support χ ⊆ Ioo L U ∧
      ∀ᶠ s in 𝓝 d₀,
        χ (c + lam s * (s - c)) = 1 ∧ ∀ x : ℝ, s ≤ x → χ x = 0 := by
  let v := c + lam d₀ * (d₀ - c)
  have cv : c < v := by dsimp [v]; nlinarith [interior.1, cd]
  have vd : v < d₀ := by dsimp [v]; nlinarith [interior.2, cd]
  have low : max c L < v := max_lt cv supportWindow.1
  have high : v < min d₀ U := lt_min vd supportWindow.2
  obtain ⟨l, lower, lv⟩ := exists_between low
  obtain ⟨m, lm, mv⟩ := exists_between lv
  obtain ⟨r, vr, upper⟩ := exists_between high
  obtain ⟨n, vn, nr⟩ := exists_between vr
  have cl : c < l := (le_max_left c L).trans_lt lower
  have Ll : L < l := (le_max_right c L).trans_lt lower
  have rd : r < d₀ := upper.trans_le (min_le_left d₀ U)
  have rU : r < U := upper.trans_le (min_le_right d₀ U)
  let χ := resolutionProfile l m n r
  have continuousCrossing : ContinuousAt (fun s => c + lam s * (s - c)) d₀ :=
    continuousAt_const.add (continuousLam.mul (continuousAt_id.sub continuousAt_const))
  refine ⟨χ, resolutionProfile_continuous l m n r,
    resolutionProfile_zero lm nr (.inl cl.le), resolutionProfile_bounds l m n r, ?_, ?_⟩
  · intro x hx
    change χ x ≠ 0 at hx
    constructor
    · by_contra bad
      exact hx (resolutionProfile_zero lm nr (.inl ((le_of_not_gt bad).trans Ll.le)))
    · by_contra bad
      exact hx (resolutionProfile_zero lm nr (.inr (rU.le.trans (le_of_not_gt bad))))
  · filter_upwards [continuousCrossing.eventually (Ioo_mem_nhds mv vn),
      (Ioi_mem_nhds rd)] with s hs rs
    refine ⟨resolutionProfile_one lm nr ⟨hs.1.le, hs.2.le⟩, ?_⟩
    intro x sx
    exact resolutionProfile_zero lm nr (.inr (rs.le.trans sx))

/-- A physical resolution supported in an arbitrarily prescribed open height
interval around the crossing.  The profile is one at the actual central
crossing and has values in `[0,1]`, so its central normal displacement is the
nonzero signed separation. -/
theorem normalRepair_localized_nearby_ambient
    (g : ℝ → Space) (p : Space →L[ℝ] ℝ) {A F N : Space}
    {c e d₀ L U : ℝ} {z lam : ℝ → ℝ}
    (inside : d₀ ∈ Ioo c e) (cg : ContinuousOn g (Icc c e))
    (dg : DifferentiableAt ℝ g c) (height : ∀ x ∈ Icc c e, p (g x) = x)
    (horizontal : p N = 0) (continuousLam : ContinuousAt lam d₀)
    (continuousZ : ∀ᶠ s in 𝓝 d₀, ContinuousAt z s)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1)
    (central : z d₀ = 0)
    (unique : ∀ᶠ s in 𝓝 d₀, ∀ l m w : ℝ,
      edge (g c) (g s) l - edge A F m = w • N → l = lam s ∧ w = z s)
    (originalClear : ∀ x ∈ Icc c e, g x ∉ edge A F '' Icc (0 : ℝ) 1)
    (supportWindow : c + lam d₀ * (d₀ - c) ∈ Ioo L U)
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : ∀ x ∈ Icc c e, advancingChord g c d₀ x ∉ R) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ c = 0 ∧ χ e = 0 ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ Function.support χ ⊆ Ioo L U ∧
      χ (c + lam d₀ * (d₀ - c)) = 1 ∧
      ∀ᶠ dstar in 𝓝 d₀, z dstar ≠ 0 →
        AmbientIsotopicFixing
          ((R ∪ edge A F '' Icc (0 : ℝ) 1) ∪ {y : Space | p y ≤ c ∨ e ≤ p y})
          (advancingChord g c dstar '' Icc c e)
          ((fun x => advancingChord g c d₀ x + (z dstar * χ x) • N) '' Icc c e) := by
  obtain ⟨χ, cχ, χc, bounds, support, profile⟩ :=
    exists_resolution_profile_local inside.1 continuousLam interior supportWindow
  have χe : χ e = 0 := profile.self_of_nhds.2 e inside.2.le
  have nearClear := normalRepair_nearby_clearance g z χ N inside cg dg continuousZ.self_of_nhds
    cχ.continuousOn R closedR centralClear
  obtain ⟨Uset, hU, Vset, hV, clearUV⟩ := mem_nhds_prod_iff.mp nearClear
  have good : ∀ᶠ s in 𝓝 d₀,
      s ∈ Uset ∩ Vset ∧ s ∈ Ioo c e ∧ ContinuousAt z s ∧
      (χ (c + lam s * (s - c)) = 1 ∧ ∀ x : ℝ, s ≤ x → χ x = 0) ∧
      (∀ l m w : ℝ, edge (g c) (g s) l - edge A F m = w • N →
        l = lam s ∧ w = z s) := by
    filter_upwards [hU, hV, Ioo_mem_nhds inside.1 inside.2,
      continuousZ, profile, unique] with s su sv sw sz sp sq
    exact ⟨⟨su,sv⟩, sw, sz, sp, sq⟩
  obtain ⟨lo, hi, centralIn, goodOn⟩ := good.exists_Ioo_subset
  refine ⟨χ, cχ, χc, χe, bounds, support, profile.self_of_nhds.1, ?_⟩
  filter_upwards [Ioo_mem_nhds centralIn.1 centralIn.2] with dstar starIn
  intro nonzero
  have pathIn : uIcc dstar d₀ ⊆ Ioo lo hi :=
    ordConnected_Ioo.uIcc_subset starIn centralIn
  have window (s : ℝ) (hs : s ∈ uIcc dstar d₀) : c < s ∧ s ≤ e :=
    ⟨(goodOn (pathIn hs)).2.1.1, (goodOn (pathIn hs)).2.1.2.le⟩
  have cz : ContinuousOn z (uIcc dstar d₀) :=
    fun s hs => (goodOn (pathIn hs)).2.2.1.continuousWithinAt
  refine normalRepair_ambient g p (A := A) (F := F) (N := N)
    (c := c) (e := e) (dstar := dstar) (d₀ := d₀) z χ lam window cg dg cz cχ.continuousOn
    height horizontal χc χe central nonzero ?_ ?_ ?_ ?_ R closedR ?_
  · intro s hs
    exact (goodOn (pathIn hs)).2.2.2.2
  · intro s hs
    exact (goodOn (pathIn hs)).2.2.2.1.1
  · intro s hs x hx
    exact (goodOn (pathIn hs)).2.2.2.1.2 x hx.1
  · intro s hs x hx
    exact originalClear x ⟨(window s hs).1.le.trans hx.1, hx.2⟩
  · intro s hs x hx
    have uv : (dstar, s) ∈ Uset ×ˢ Vset :=
      ⟨(goodOn starIn).1.1, (goodOn (pathIn hs)).1.2⟩
    exact clearUV uv x hx


end
end Trefoil.FixedReturn
