import TrexagonCompat
import Trefoil.TransverseContact
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Trefoil
open Set Filter
open scoped Topology

theorem transverse_crossed_cuts (K : AnalyticKnot) {a t u z : ℝ}
    (hau : a < u) (hut : u < t) (ht : t < a + 1)
    (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (transverse : transverseHit K a t u) :
    ∃ cuts : ℝ → Space,
      Tendsto cuts (𝓝 0) (𝓝 !₂[t, u, z]) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        let v := cuts h
        a < v 1 - h ∧ v 1 - h < u ∧ u < v 1 + h ∧
        v 1 + h < v 0 ∧ v 0 < a + 1 ∧ v 2 ∈ Ioo (0 : ℝ) 1 ∧
        edge (K.curve (v 1 - h)) (K.curve (v 1 + h)) (1/2) =
          edge (K.curve a) (K.curve (v 0)) (v 2) ∧
        LinearIndependent ℝ ![deriv K.curve (v 0),
          K.curve (v 1 + h) - K.curve (v 1 - h), K.curve (v 0) - K.curve a] := by
  let p : ℝ × Space := (0, !₂[t,u,z])
  let P (j : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) j
  let first : (ℝ × Space) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Space
  let coord (j : Fin 3) : (ℝ × Space) →L[ℝ] ℝ :=
    (P j).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  let D (j : Fin 3) := ((1 : ℝ →L[ℝ] ℝ).smulRight
    (deriv K.curve (p.2 j))).comp (coord j)
  let F (q : ℝ × Space) : Space :=
    (1/2 : ℝ) • (K.curve (q.2 1 - q.1) + K.curve (q.2 1 + q.1)) -
      K.curve a - q.2 2 • (K.curve (q.2 0) - K.curve a)
  let G (q : ℝ × Space) := (q.1,F q)
  have dK (s : ℝ) : HasStrictDerivAt K.curve (deriv K.curve s) s :=
    ((K.analytic s trivial).contDiffAt (n := 1)).hasStrictDerivAt_deriv (by norm_num)
  have dcoord (j : Fin 3) : HasStrictFDerivAt (fun q : ℝ × Space => K.curve (q.2 j)) (D j) p :=
    (dK (p.2 j)).hasStrictFDerivAt.comp p (coord j).hasStrictFDerivAt
  let M := (1 : ℝ →L[ℝ] ℝ).smulRight (deriv K.curve u)
  have dminus : HasStrictFDerivAt (fun q : ℝ × Space => K.curve (q.2 1 - q.1))
      (M.comp (coord 1 - first)) p := by
    apply HasStrictFDerivAt.comp p _ (coord 1 - first).hasStrictFDerivAt
    simpa [p, coord, first, P] using! (dK u).hasStrictFDerivAt
  have dplus : HasStrictFDerivAt (fun q : ℝ × Space => K.curve (q.2 1 + q.1))
      (M.comp (coord 1 + first)) p := by
    apply HasStrictFDerivAt.comp p _ (coord 1 + first).hasStrictFDerivAt
    simpa [p, coord, first, P] using! (dK u).hasStrictFDerivAt
  have dmid : HasStrictFDerivAt
      (fun q : ℝ × Space => (1/2 : ℝ) • (K.curve (q.2 1 - q.1) + K.curve (q.2 1 + q.1)))
      (D 1) p := by
    convert! (dminus.add dplus).const_smul (1/2 : ℝ) using 1
    apply ContinuousLinearMap.ext
    intro q
    change q.2 1 • deriv K.curve u =
      (1/2 : ℝ) • ((q.2 1 - q.1) • deriv K.curve u + (q.2 1 + q.1) • deriv K.curve u)
    module
  let A := D 1 - (z • D 0 + (coord 2).smulRight (K.curve t - K.curve a))
  have dFraw := (dmid.sub_const (K.curve a)).sub
    ((coord 2).hasStrictFDerivAt.smul ((dcoord 0).sub_const (K.curve a)))
  have dF : HasStrictFDerivAt F A p := dFraw
  let L := first.prod A
  have dG : HasStrictFDerivAt G L p := first.hasStrictFDerivAt.prodMk dF
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : v.2 1 • deriv K.curve u -
        (z • (v.2 0 • deriv K.curve t) + v.2 2 • (K.curve t - K.curve a)) = 0 :=
      congrArg Prod.snd hv
    have eq : (-(z * v.2 0)) • deriv K.curve t + v.2 1 • deriv K.curve u +
        (-v.2 2) • (K.curve t - K.curve a) = 0 := by
      rw [neg_smul, neg_smul, mul_smul]
      abel_nf at hv2 ⊢
      exact hv2
    obtain ⟨x, y, w⟩ := transverse _ _ _ eq
    have x0 := (mul_eq_zero.mp (neg_eq_zero.mp x)).resolve_left hz.1.ne'
    apply Prod.ext hv1
    ext j
    fin_cases j <;> first | exact x0 | exact y | exact neg_eq_zero.mp w
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt G iso.toContinuousLinearMap p := dG
  let e := strict.toOpenPartialHomeomorph G
  have ep : p ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have gp : G p = (0,0) := by
    refine Prod.ext (show (G p).1 = (0, (0 : Space)).1 from rfl) ?_
    change F p = 0
    dsimp [F, p]
    change (1/2 : ℝ) • (K.curve (u-0) + K.curve (u+0)) - K.curve a -
      z • (K.curve t - K.curve a) = 0
    rw [sub_zero, add_zero]
    rw [hit]
    unfold edge
    module
  let cuts (h : ℝ) := (e.symm (h,0)).2
  have inp : e.symm (0,0) = p := by rw [←gp]; exact e.left_inv ep
  have dh : HasDerivAt (fun h : ℝ => (h, (0 : Space))) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Space))
  have dinv : HasStrictFDerivAt e.symm iso.symm.toContinuousLinearMap (0,0) := by
    rw [←gp]
    exact strict.to_localInverse
  have inverseVec : iso.symm (1,0) = (1,0) := by
    apply iso.injective
    rw [iso.apply_symm_apply]
    change (1,0) = (1,A (1,0))
    simp [A, D, coord]
  have dc : HasDerivAt cuts 0 0 := by
    have H := dinv.hasFDerivAt.comp_hasDerivAt 0 dh
    rw [ContinuousLinearEquiv.coe_coe, inverseVec] at H
    exact H.snd
  have c0 : cuts 0 = !₂[t,u,z] := congrArg Prod.snd inp
  have lim := dc.continuousAt
  rw [ContinuousAt, c0] at lim
  have full : ∀ᶠ h in 𝓝 (0 : ℝ), G (e.symm (h,0)) = (h,0) := by
    have hmem : (0,0) ∈ e.target := gp ▸ e.map_source ep
    filter_upwards [dh.continuousAt.eventually (e.open_target.mem_nhds hmem)] with h hh
    exact e.right_inv hh
  have firstEq : ∀ᶠ h in 𝓝 (0 : ℝ), (e.symm (h,0)).1 = h :=
    full.mono fun _ h => congrArg Prod.fst h
  have secondEq : ∀ᶠ h in 𝓝 (0 : ℝ), F (h, cuts h) = 0 := by
    filter_upwards [firstEq, full] with h eq both
    have E := congrArg Prod.snd both
    change F (e.symm (h,0)) = 0 at E
    have point : (h, cuts h) = e.symm (h,0) := Prod.ext eq.symm rfl
    rwa [point]
  have midDeriv : HasDerivAt (fun h => cuts h 1) 0 0 := by
    simpa [P] using! (P 1).hasFDerivAt.comp_hasDerivAt 0 dc
  have derivativeBound : ∀ᶠ h in 𝓝[>] (0 : ℝ), |cuts h 1 - u| < h := by
    have L := hasDerivAt_iff_tendsto_slope.mp midDeriv
    have Hw : ∀ᶠ h in 𝓝[>] (0 : ℝ), slope (fun h => cuts h 1) 0 h ∈ Ioo (-1 : ℝ) 1 :=
      (L.mono_left (nhdsGT_le_nhdsNE 0)).eventually
        (isOpen_Ioo.mem_nhds (by norm_num))
    filter_upwards [Hw, self_mem_nhdsWithin] with h hd hh
    have hp : 0 < h := hh
    change -1 < slope (fun h => cuts h 1) 0 h ∧ slope (fun h => cuts h 1) 0 h < 1 at hd
    rw [slope, sub_zero, smul_eq_mul, c0, inv_mul_eq_div] at hd
    change -1 < (cuts h 1 - u) / h ∧ (cuts h 1 - u) / h < 1 at hd
    exact abs_lt.mpr ⟨by linarith [(lt_div_iff₀ hp).mp hd.1],
      by linarith [(div_lt_iff₀ hp).mp hd.2]⟩
  have cLim (j : Fin 3) : Tendsto (fun h => cuts h j) (𝓝 0) (𝓝 ((!₂[t,u,z] : Space) j)) :=
    ((P j).continuous.tendsto _).comp lim
  have hLim : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
  have bounds : ∀ᶠ h in 𝓝 (0 : ℝ), a < cuts h 1 - h ∧ cuts h 1 + h < cuts h 0 ∧
      cuts h 0 < a + 1 ∧ cuts h 2 ∈ Ioo (0 : ℝ) 1 := by
    have sub := (cLim 1).sub hLim
    have add := (cLim 1).add hLim
    change Tendsto (fun h => cuts h 1 - h) (𝓝 0) (𝓝 (u - 0)) at sub
    change Tendsto (fun h => cuts h 1 + h) (𝓝 0) (𝓝 (u + 0)) at add
    rw [sub_zero] at sub
    rw [add_zero] at add
    exact (sub.eventually_const_lt hau).and ((add.eventually_lt (cLim 0) hut).and
      (((cLim 0).eventually_lt_const ht).and ((cLim 2).eventually (isOpen_Ioo.mem_nhds hz))))
  have secantLim : Tendsto
      (fun h : ℝ => h⁻¹ • (K.curve (cuts h 1 + h) - K.curve (cuts h 1 - h)))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) • deriv K.curve u)) := by
    have at0 : cuts 0 1 = u := by rw [c0]; rfl
    have pder : HasDerivAt (fun h => cuts h 1 + h) 1 0 := by
      simpa using! midDeriv.add (hasDerivAt_id (0 : ℝ))
    have mder : HasDerivAt (fun h => cuts h 1 - h) (-1) 0 := by
      simpa using! midDeriv.sub (hasDerivAt_id (0 : ℝ))
    have dplus : HasDerivAt (fun h => K.curve (cuts h 1 + h)) (deriv K.curve u) 0 := by
      have H : HasDerivAt K.curve (deriv K.curve u) ((fun h : ℝ => cuts h 1+h) 0) := by
        simpa [at0] using! (dK u).hasDerivAt
      simpa [Function.comp_def] using! H.scomp (h := fun h : ℝ => cuts h 1+h) (0 : ℝ) pder
    have dminus : HasDerivAt (fun h => K.curve (cuts h 1 - h)) (-deriv K.curve u) 0 := by
      have H : HasDerivAt K.curve (deriv K.curve u) ((fun h : ℝ => cuts h 1-h) 0) := by
        simpa [at0] using! (dK u).hasDerivAt
      simpa [Function.comp_def] using! H.scomp (h := fun h : ℝ => cuts h 1-h) (0 : ℝ) mder
    have H := (dplus.sub dminus).tendsto_slope_zero_right
    simpa [at0, two_smul] using! H
  have limK (j : Fin 3) : Tendsto (fun h => K.curve (cuts h j)) (𝓝 0)
      (𝓝 (K.curve ((!₂[t,u,z] : Space) j))) :=
    (dK _).continuousAt.tendsto.comp (cLim j)
  have cdK := (K.analytic.contDiff (n := 1)).continuous_deriv le_rfl
  let V (h : ℝ) : Fin 3 → Space := ![deriv K.curve (cuts h 0),
    h⁻¹ • (K.curve (cuts h 1 + h) - K.curve (cuts h 1 - h)), K.curve (cuts h 0)-K.curve a]
  let V₀ : Fin 3 → Space := ![deriv K.curve t, (2:ℝ) • deriv K.curve u, K.curve t-K.curve a]
  have Vlim : Tendsto V (𝓝[>] 0) (𝓝 V₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact ((cdK.tendsto _).comp (cLim 0)).mono_left nhdsWithin_le_nhds
    · exact secantLim
    · exact ((limK 0).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have independent : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      LinearIndependent ℝ ![deriv K.curve (cuts h 0), K.curve (cuts h 1 + h) -
        K.curve (cuts h 1 - h), K.curve (cuts h 0)-K.curve a] := by
    have base : LinearIndependent ℝ V₀ := by
      apply Fintype.linearIndependent_iff.mpr
      intro k eq i
      simp only [Fin.sum_univ_three] at eq
      change k 0 • deriv K.curve t + k 1 • ((2:ℝ) • deriv K.curve u) +
        k 2 • (K.curve t-K.curve a) = 0 at eq
      rw [smul_smul] at eq
      obtain ⟨x,y,w⟩ := transverse _ _ _ eq
      have y0 : k 1 = 0 := by linarith
      fin_cases i <;> assumption
    have stable := Vlim.eventually (isOpen_setOf_linearIndependent.mem_nhds base)
    filter_upwards [stable, self_mem_nhdsWithin] with h hv hh
    apply Fintype.linearIndependent_iff.mpr
    intro k eq i
    let c : Fin 3 → ℝ := ![k 0, h * k 1, k 2]
    have hc : ∑ j, c j • V h j = 0 := by
      simp only [Fin.sum_univ_three] at eq ⊢
      change k 0 • deriv K.curve (cuts h 0) + (h*k 1) •
        (h⁻¹ • (K.curve (cuts h 1 + h)-K.curve (cuts h 1-h))) +
          k 2 • (K.curve (cuts h 0)-K.curve a) = 0
      rw [smul_smul, mul_comm h, mul_assoc, mul_inv_cancel₀ ((mem_Ioi.mp hh).ne'), mul_one]
      exact eq
    have zero := Fintype.linearIndependent_iff.mp hv c hc i
    fin_cases i
    · exact zero
    · exact (mul_eq_zero.mp zero).resolve_left (mem_Ioi.mp hh).ne'
    · exact zero
  refine ⟨cuts, lim, ?_⟩
  filter_upwards [derivativeBound, nhdsWithin_le_nhds bounds,
    nhdsWithin_le_nhds secondEq, independent] with h hb H E hv
  refine ⟨H.1, ?_, ?_, H.2.1, H.2.2.1, H.2.2.2, ?_, hv⟩
  · linarith [(abs_lt.mp hb).2]
  · linarith [(abs_lt.mp hb).1]
  · unfold edge
    calc
      (1 - (1 / 2 : ℝ)) • K.curve (cuts h 1 - h) + (1 / 2 : ℝ) • K.curve (cuts h 1 + h) =
        F (h, cuts h) + ((1 - cuts h 2) • K.curve a + cuts h 2 • K.curve (cuts h 0)) := by dsimp [F]; module
      _ = _ := by rw [E, zero_add]

theorem crossed_secant_wall (K : AnalyticKnot) {a l r b z : ℝ}
    (hit : edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) z)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r - K.curve l, K.curve b - K.curve a]) :
    ∃ N : Space →L[ℝ] ℝ,
      N (K.curve l) = N (K.curve a) ∧ N (K.curve r) = N (K.curve a) ∧
      HasDerivAt (fun t => N (K.curve t) - N (K.curve a)) 1 b ∧
      (∀ᶠ h in 𝓝[<] (0 : ℝ), N (K.curve (b+h)) < N (K.curve a)) ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), N (K.curve a) < N (K.curve (b+h))) ∧
      ∀ t : ℝ, N (K.curve t) ≠ N (K.curve a) →
        Disjoint (edge (K.curve a) (K.curve t) '' Ioo 0 1)
          (edge (K.curve l) (K.curve r) '' Icc 0 1) := by
  let v : Fin 3 → Space :=
    ![deriv K.curve b, K.curve r - K.curve l, K.curve b - K.curve a]
  let B := basisOfLinearIndependentOfCardEqFinrank independent
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bV : (B : Fin 3 → Space) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.coord 0)
  have coord (i : Fin 3) : N (v i) = if (i : Fin 3) = 0 then 1 else 0 := by
    rw [← bV]
    simp [N, Module.Basis.coord_apply, Finsupp.single_apply]
  have d : N (deriv K.curve b) = 1 := by simpa [v] using! coord 0
  have eqLR : N (K.curve r) = N (K.curve l) := by
    have T : N (K.curve r - K.curve l) = 0 := by simpa [v] using! coord 1
    simpa [map_sub, sub_eq_zero] using! T
  have eqBA : N (K.curve b) = N (K.curve a) := by
    have T : N (K.curve b - K.curve a) = 0 := by simpa [v] using! coord 2
    simpa [map_sub, sub_eq_zero] using! T
  have height (p q : Space) (x : ℝ) : N (edge p q x) = (1-x)*N p + x*N q := by
    simp [edge]
  have eqLA : N (K.curve l) = N (K.curve a) := by
    have T := congrArg N hit
    rw [height, height, eqLR, eqBA] at T
    linarith
  let f (t : ℝ) := N (K.curve t) - N (K.curve a)
  have f0 : f b = 0 := sub_eq_zero.mpr eqBA
  have df : HasDerivAt f 1 b := by
    have D := ((K.analytic b trivial).differentiableAt.hasDerivAt :
      HasDerivAt K.curve (deriv K.curve b) b)
    simpa [d, f] using! (N.hasFDerivAt.comp_hasDerivAt b D).sub_const (N (K.curve a))
  refine ⟨N, eqLA, eqLR.trans eqLA, df, ?_, ?_, ?_⟩
  · have slopes := df.tendsto_slope_zero_left.eventually
      (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num))
    filter_upwards [slopes, self_mem_nhdsWithin] with h hq hh
    change 0 < h⁻¹ * (f (b+h) - f b) at hq
    rw [f0, sub_zero, inv_mul_eq_div] at hq
    have neg : f (b+h) < 0 := by
      have hn : h < 0 := hh
      exact (lt_of_not_ge (fun H => (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos H hn.le)) hq))
    exact sub_neg.mp neg
  · have slopes := df.tendsto_slope_zero_right.eventually
      (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num))
    filter_upwards [slopes, self_mem_nhdsWithin] with h hq hh
    change 0 < h⁻¹ * (f (b+h) - f b) at hq
    rw [f0, sub_zero, inv_mul_eq_div] at hq
    exact sub_pos.mp ((div_pos_iff_of_pos_right (mem_Ioi.mp hh)).mp hq)
  · intro t ht
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨w, _, eq⟩
    apply ht
    have E := congrArg N eq
    rw [height, height, eqLR, eqLA] at E
    have zero : u * (N (K.curve t) - N (K.curve a)) = 0 := by linear_combination -E
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hu.1.ne')

end Trefoil
