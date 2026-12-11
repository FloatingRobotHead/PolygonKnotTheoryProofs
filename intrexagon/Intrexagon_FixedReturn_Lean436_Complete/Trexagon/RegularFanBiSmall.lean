import TrexagonCompat
import RegularFanCenter
import RegularInverseBall

namespace Trefoil.Slide.SourceFan
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
variable {K : AnalyticKnot} {a b : ℝ}

theorem marked_movie_fixing_exterior_small_center_fixed {n : ℕ} (F : SourceFan K a b)
    (ordinary : deriv F.h b ≠ 0) (q : Fin n → ℝ) (qn : ∀ j, q j ≠ 0)
    :
    ∃ radius : Fin n → ℝ, (∀ j, 0 < radius j) ∧
      ∀ (S : Set Space) (δ : ℝ), 0 < δ →
      (∀ x ∈ S, F.D (x-F.O) ≠ 0 → |F.angle x-F.h b| < δ →
        |F.scale x-clipScale (F.scale x)| < δ → ‖F.err x‖ < δ → False) →
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ path : C(Time,ℝ), (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ u x, x ∈ S → H u x=x) ∧
        (∀ u, H u '' (K.curve '' Icc F.l (path 0)) = K.curve '' Icc F.l (path u)) ∧
        (∀ u k, k ∈ Icc (0:ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ j, ∃ c : ℝ≥0, (c:ℝ) < ε ∧ ∀ u,
          LipschitzOnWith c (fun x => H u x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j)) ∧
          ‖H u (F.O+q j • F.V (F.h b))-(F.O+q j • F.V (F.h b))‖ < radius j/8 ∧
          ‖H u (F.O+q j • F.V (F.h b))-(F.O+q j • F.V (F.h b))‖ < ε := by
  classical
  have fixedEstimates (j : Fin n) := F.masked_displacement_small_uniform_fixed ordinary (qn j)
  choose radius radiuspos allEstimates using fixedEstimates
  refine ⟨radius,radiuspos,?_⟩
  intro S δ δpos clear
  obtain ⟨L,R,hc,η₀,η₀pos,movie⟩ := F.marked_movie_fixing_exterior_formula S δpos clear
  have estimates (j : Fin n) := allEstimates j L R δ hc δpos
  choose tolerance C tolpos estimate using estimates
  intro ε εpos
  have centers (j : Fin n) := maskedDisplacement_center_small F.toFan (δ := δ) hc
    (F.O+q j • F.V (F.h b))
    (show 0 < min (radius j/8) ε from
      lt_min (div_pos (radiuspos j) (by norm_num)) εpos)
  choose σ σpos centerEstimate using centers
  let ν (j : Fin n) := min (tolerance j/4) (min (σ j/2) (ε/(4*((C j:ℝ)+1))))
  have νpos (j : Fin n) : 0 < ν j :=
    lt_min (div_pos (tolpos j) (by norm_num))
      (lt_min (half_pos (σpos j)) (div_pos εpos (by positivity)))
  have near (j : Fin n) : ∀ᶠ s in 𝓝 b, dist (F.h s) (F.h b) < ν j :=
    (F.cont_at ⟨F.al.trans F.lb,F.br.trans F.ra⟩).eventually (ball_mem_nhds _ (νpos j))
  obtain ⟨η₁,η₁pos,angles⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr near)
  refine ⟨min η₀ η₁,lt_min η₀pos η₁pos,?_⟩
  intro path close
  obtain ⟨H,cf,ci,zero,fixed,cap,chord,formula⟩ := movie path
    (fun u => (close u).trans_le (min_le_left ..))
  refine ⟨H,cf,ci,zero,fixed,cap,chord,?_⟩
  intro j
  let cj : ℝ≥0 := Real.toNNReal (2*ν j) * C j
  have angular (u : Time) : dist (F.h (path u)) (F.h b) < ν j :=
    angles ((close u).trans_le (min_le_right ..)) j
  have difference (u : Time) : |F.h (path u)-F.h (path 0)| < 2*ν j := by
    rw [←Real.dist_eq]
    apply (dist_triangle _ (F.h b) _).trans_lt
    rw [dist_comm (F.h b)]
    linarith [angular u,angular 0]
  have stepSmall (u : Time) : |F.h (path u)-F.h (path 0)| < tolerance j := by
    have small : ν j ≤ tolerance j/4 := min_le_left ..
    linarith [difference u,tolpos j]
  have startSmall : |F.h (path 0)-F.h b| < tolerance j := by
    have start := angular 0
    rw [Real.dist_eq] at start
    have small : ν j ≤ tolerance j/4 := min_le_left ..
    linarith [tolpos j]
  have rate : ν j*(4*((C j:ℝ)+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  have cjSmall : (cj:ℝ) < ε := by
    change (Real.toNNReal (2*ν j):ℝ)*(C j:ℝ) < ε
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (νpos j).le)]
    nlinarith [νpos j,(C j).coe_nonneg]
  refine ⟨cj,cjSmall,?_⟩
  intro u
  have eq : (fun x => H u x-x) =
      maskedDisplacement F.toFan L R (F.h (path 0)) δ (F.h (path u)) := by
    funext x
    rw [formula]
    rfl
  constructor
  · rw [eq]
    apply lipschitzOnWith_iff_restrict.mpr
    apply (estimate j _ _ startSmall (stepSmall u)).to_restrict.weaken
    change ‖F.h (path u)-F.h (path 0)‖₊*C j ≤ Real.toNNReal (2*ν j)*C j
    apply mul_le_mul_left
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (νpos j).le)]
    simpa only [coe_nnnorm,Real.norm_eq_abs] using! (difference u).le
  · rw [congrFun eq]
    have tol : ν j < σ j :=
      ((min_le_right ..).trans (min_le_left ..)).trans_lt (half_lt_self (σpos j))
    exact lt_min_iff.mp (centerEstimate j _ _ ((angular 0).trans tol) ((angular u).trans tol))

theorem marked_movie_fixing_exterior_small_center {n : ℕ} (F : SourceFan K a b)
    (ordinary : deriv F.h b ≠ 0) (q : Fin n → ℝ) (qn : ∀ j, q j ≠ 0)
    (S : Set Space) {δ : ℝ} (δpos : 0 < δ)
    (clear : ∀ x ∈ S, F.D (x-F.O) ≠ 0 → |F.angle x-F.h b| < δ →
      |F.scale x-clipScale (F.scale x)| < δ → ‖F.err x‖ < δ → False) :
    ∃ radius : Fin n → ℝ, (∀ j, 0 < radius j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ path : C(Time,ℝ), (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ u x, x ∈ S → H u x=x) ∧
        (∀ u, H u '' (K.curve '' Icc F.l (path 0)) = K.curve '' Icc F.l (path u)) ∧
        (∀ u k, k ∈ Icc (0:ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ j, ∃ c : ℝ≥0, (c:ℝ) < ε ∧ ∀ u,
          LipschitzOnWith c (fun x => H u x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j)) ∧
          ‖H u (F.O+q j • F.V (F.h b))-(F.O+q j • F.V (F.h b))‖ < radius j/8 ∧
          ‖H u (F.O+q j • F.V (F.h b))-(F.O+q j • F.V (F.h b))‖ < ε := by
  obtain ⟨radius,positive,movie⟩ := F.marked_movie_fixing_exterior_small_center_fixed ordinary q qn
  exact ⟨radius,positive,movie S δ δpos clear⟩

end
end Trefoil.Slide.SourceFan
