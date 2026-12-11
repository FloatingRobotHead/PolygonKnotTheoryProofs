import AlignedSpectatorClearance

/-!
# Spectator clearance from the required station comparisons

The hypotheses compare an earlier contact only with the line hits in the
selected later arc. No global agreement of line order and source order is used.
The stability theorem allows the cone vertex, its generators, and the spectator
set to move simultaneously.
-/

namespace Trefoil.Intrexagon

open Set Metric AlignedCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The compact cone on a compact set, with an arbitrary vertex. -/
theorem sweep_compact (o : E) {S : Set E} (compact : IsCompact S) :
    IsCompact (sweep o S) := by
  have eq : sweep o S =
      (fun z : ℝ × E => (1-z.1) • o + z.1 • z.2) '' (Icc 0 1 ×ˢ S) := by
    ext y
    constructor
    · rintro ⟨r,hr,x,hx,rfl⟩
      exact ⟨(r,x),⟨hr,hx⟩,rfl⟩
    · rintro ⟨⟨r,x⟩,⟨hr,hx⟩,rfl⟩
      exact ⟨r,hr,x,hx,rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod compact).image (by fun_prop)

/-- Translation commutes with taking the compact cone. -/
theorem sub_mem_sweep_iff (A o y : E) (S : Set E) :
    y - A ∈ sweep (o - A) ((fun x => x - A) '' S) ↔ y ∈ sweep o S := by
  constructor
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,hit⟩
    refine ⟨r,hr,x,hx,?_⟩
    apply sub_left_injective (b := A)
    calc
      y-A = (1-r) • (o-A)+r • (x-A) := hit
      _ = ((1-r) • o+r • x)-A := by module
  · rintro ⟨r,hr,x,hx,rfl⟩
    exact ⟨r,hr,x-A,mem_image_of_mem _ hx,by module⟩

/-- A point before every line hit of a set cannot belong to its cone from the
terminal station. Coordinates here put the anchor at zero and the terminal
station at `d`. -/
theorem earlier_station_not_mem_late_cone {d : E} (nonzero : d ≠ 0)
    {x : ℝ} (before_terminal : x < 1) {T : Set E}
    (later_hits : ∀ z : ℝ, z • d ∈ T → x < z) :
    x • d ∉ sweep d T := by
  rintro ⟨r,hr,Y,hY,hit⟩
  have rp : 0 < r := by
    rcases hr.1.eq_or_lt with zero | pos
    · rw [←zero,zero_smul,sub_zero,one_smul,add_zero] at hit
      have h : x=1 := smul_left_injective ℝ nonzero (hit.trans (one_smul ℝ d).symm)
      exact (before_terminal.ne h).elim
    · exact pos
  let z := (x-(1-r))/r
  have scaled : r • Y = (x-(1-r)) • d := by
    rw [sub_smul]
    calc
      r • Y = ((1-r) • d + r • Y) - (1-r) • d := by abel
      _ = x • d - (1-r) • d := by rw [←hit]
  have equal : Y=z • d := by
    calc
      Y = r⁻¹ • (r • Y) := (inv_smul_smul₀ rp.ne' Y).symm
      _ = (r⁻¹*(x-(1-r))) • d := by rw [scaled,mul_smul]
      _ = z • d := by congr 1; dsimp [z]; ring
  have zx : z ≤ x := by
    apply (div_le_iff₀ rp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr before_terminal.le)]
  exact (not_lt_of_ge zx) (later_hits z (equal ▸ hY))

/-- Exposure reduces the preceding hypothesis to physical stations. -/
theorem earlier_station_not_mem_late_cone_of_support {d : E}
    (height : E →ₗ[ℝ] ℝ) (positive_terminal : 0 < height d)
    {x : ℝ} (before_terminal : x < 1) {T : Set E}
    (support : ∀ Y ∈ T, 0 < height Y)
    (later_hits : ∀ z ∈ Ioo (0 : ℝ) 1, z • d ∈ T → x < z) :
    x • d ∉ sweep d T := by
  apply earlier_station_not_mem_late_cone
    (fun zero => by rw [zero,map_zero] at positive_terminal; exact lt_irrefl _ positive_terminal)
    before_terminal
  intro z hz
  by_cases terminal : 1 ≤ z
  · exact before_terminal.trans_le terminal
  · have positive := support _ hz
    rw [map_smul,smul_eq_mul] at positive
    have zp : 0 < z := (mul_pos_iff_of_pos_right positive_terminal).mp positive
    exact later_hits z ⟨zp,lt_of_not_ge terminal⟩ hz

/-- Moving the vertex and every generator by at most `ε` moves every cone point
by at most `ε`. -/
theorem sweep_subset_balls {o p : E} {S U : Set E} {ε : ℝ}
    (vertex : dist o p ≤ ε) (generators : U ⊆ balls ε S) :
    sweep o U ⊆ balls ε (sweep p S) := by
  rintro y ⟨r,hr,x,hx,rfl⟩
  obtain ⟨z,hz,close⟩ := generators hx
  refine ⟨(1-r) • p+r • z,⟨r,hr,z,hz,rfl⟩,?_⟩
  rw [dist_eq_norm] at vertex close ⊢
  calc
    ‖(1-r) • o+r • x-((1-r) • p+r • z)‖
        = ‖(1-r) • (o-p)+r • (x-z)‖ := by congr 1; module
    _ ≤ ‖(1-r) • (o-p)‖+‖r • (x-z)‖ := norm_add_le _ _
    _ = (1-r)*‖o-p‖+r*‖x-z‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
    _ ≤ (1-r)*ε+r*ε := add_le_add
      (mul_le_mul_of_nonneg_left vertex (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left close hr.1)
    _ = ε := by ring

/-- A compact cone and a disjoint closed spectator set admit one clearance
budget for all sufficiently small perturbations. -/
theorem stable_cone_clearance {o : E} {T S : Set E}
    (compact : IsCompact T) (closed : IsClosed S)
    (clear : Disjoint (sweep o T) S) :
    ∃ ε > 0, ∀ (p : E) (U B : Set E), dist p o ≤ ε →
      U ⊆ balls ε T → B ⊆ balls ε S → Disjoint (sweep p U) B := by
  obtain ⟨ε,positive,apart⟩ := clear.exists_cthickenings (sweep_compact o compact) closed
  refine ⟨ε,positive,?_⟩
  intro p U B vertex generators spectators
  apply apart.mono
  · intro y hy
    obtain ⟨z,hz,near⟩ := sweep_subset_balls vertex generators hy
    exact mem_cthickening_of_dist_le y z ε _ hz near
  · intro y hy
    obtain ⟨z,hz,near⟩ := spectators hy
    exact mem_cthickening_of_dist_le y z ε _ hz near

/-- The earlier contact has a protected neighborhood, uniformly for nearby
terminal points and nearby late arcs. -/
theorem stable_earlier_station_clearance {d : E} (nonzero : d ≠ 0)
    {x : ℝ} (before_terminal : x < 1) {T : Set E} (compact : IsCompact T)
    (later_hits : ∀ z : ℝ, z • d ∈ T → x < z) :
    ∃ ε > 0, ∀ (p : E) (U B : Set E), dist p d ≤ ε →
      U ⊆ balls ε T → B ⊆ balls ε {x • d} → Disjoint (sweep p U) B := by
  exact stable_cone_clearance compact isClosed_singleton
    (Set.disjoint_singleton_right.mpr
      (earlier_station_not_mem_late_cone nonzero before_terminal later_hits))

end Trefoil.Intrexagon
