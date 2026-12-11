module

public import KnotRemanence.LongCutInversion
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
namespace KnotRemanence

open Set Filter Topology OnePoint
noncomputable section

theorem cutSpaceSquare_nonneg (p : PullSpace) : 0 ≤ cutSpaceSquare p := by
  unfold cutSpaceSquare cutPlaneSquare
  positivity

theorem cutSpaceSquare_dominates (p : PullSpace) (i : Fin 3) :
    p i ^ 2 ≤ cutSpaceSquare p := by
  unfold cutSpaceSquare cutPlaneSquare
  fin_cases i
  · change p 0^2 ≤ _
    linarith [sq_nonneg (p 1),sq_nonneg (p 2)]
  · change p 1^2 ≤ _
    linarith [sq_nonneg (p 0),sq_nonneg (p 2)]
  · change p 2^2 ≤ _
    linarith [sq_nonneg (p 0),sq_nonneg (p 1)]

theorem norm_sq_le_cutSpaceSquare (p : PullSpace) : ‖p‖^2 ≤ cutSpaceSquare p := by
  have h : ‖p‖ ≤ Real.sqrt (cutSpaceSquare p) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact Real.norm_eq_abs _ ▸ Real.abs_le_sqrt (cutSpaceSquare_dominates p i)
  nlinarith [Real.sq_sqrt (cutSpaceSquare_nonneg p),Real.sqrt_nonneg (cutSpaceSquare p),
    norm_nonneg p]

theorem cutSpaceSquare_tendsto_atTop :
    Tendsto cutSpaceSquare (coclosedCompact PullSpace) atTop := by
  rw [coclosedCompact_eq_cocompact]
  have h : Tendsto (fun p : PullSpace => ‖p‖) (cocompact PullSpace) atTop :=
    tendsto_norm_cocompact_atTop
  exact tendsto_atTop_mono norm_sq_le_cutSpaceSquare (by simpa [pow_two] using h.atTop_mul_atTop₀ h)

def cutSphereSquare (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2+v 1 ^ 2+v 2 ^ 2+v 3 ^ 2

abbrev CutSphere := {v : Fin 4 → ℝ // cutSphereSquare v = 1}

def cutNorth : CutSphere := ⟨![0,0,0,1],by norm_num [cutSphereSquare]⟩

def cutStereo (p : PullSpace) : CutSphere :=
  ⟨![2*p 0/(1+cutSpaceSquare p),2*p 1/(1+cutSpaceSquare p),
      2*p 2/(1+cutSpaceSquare p),(cutSpaceSquare p-1)/(1+cutSpaceSquare p)],by
    let d := cutSpaceSquare p
    have hd : 1+d ≠ 0 := by linarith [cutSpaceSquare_nonneg p]
    change (2*p 0/(1+d))^2+(2*p 1/(1+d))^2+(2*p 2/(1+d))^2+
      ((d-1)/(1+d))^2 = 1
    field_simp
    dsimp [d,cutSpaceSquare,cutPlaneSquare]
    ring⟩

theorem cutStereo_continuous : Continuous cutStereo := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hd : Continuous (fun p : PullSpace => cutSpaceSquare p) := by
    have h (j : Fin 3) : Continuous (fun p : PullSpace => p j^2) := (continuous_apply j).pow _
    exact ((h 0).add (h 1)).add (h 2)
  have hh : Continuous (fun p : PullSpace => 1+cutSpaceSquare p) := continuous_const.add hd
  have ha (j : Fin 3) : Continuous (fun p : PullSpace => 2*p j/(1+cutSpaceSquare p)) :=
    ((continuous_apply j).const_mul _).div hh (fun p => by linarith [cutSpaceSquare_nonneg p])
  fin_cases i
  · exact ha 0
  · exact ha 1
  · exact ha 2
  · exact (hd.sub continuous_const).div hh (fun p => by linarith [cutSpaceSquare_nonneg p])

theorem cutStereo_horizontal_bound (p : PullSpace) (i : Fin 3) :
    ‖2*p i/(1+cutSpaceSquare p)‖ ≤ 2*‖p‖⁻¹ := by
  by_cases hp : p = 0
  · subst p
    change ‖2*0/(1+cutSpaceSquare 0)‖ ≤ 2*‖(0:PullSpace)‖⁻¹
    simp
  have hpos := norm_pos_iff.mpr hp
  have hd : 0 < 1+cutSpaceSquare p := by linarith [cutSpaceSquare_nonneg p]
  rw [norm_div,norm_mul,show ‖(2:ℝ)‖ = 2 by norm_num,Real.norm_of_nonneg hd.le]
  apply (div_le_iff₀ hd).mpr
  have he : (2*‖p‖⁻¹)*(‖p‖^2) = 2*‖p‖ := by field_simp
  calc
    _ ≤ 2*‖p‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (by norm_num)
    _ = (2*‖p‖⁻¹)*(‖p‖^2) := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_sq_le_cutSpaceSquare p]) (by positivity)

theorem cutStereo_tendsto :
    Tendsto cutStereo (coclosedCompact PullSpace) (𝓝 cutNorth) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  have hnorm : Tendsto (fun p : PullSpace => ‖p‖) (coclosedCompact PullSpace) atTop := by
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_norm_cocompact_atTop
  have hi := tendsto_inv_atTop_zero.comp hnorm
  have h (i : Fin 3) :
      Tendsto (fun p : PullSpace => 2*p i/(1+cutSpaceSquare p))
        (coclosedCompact PullSpace) (𝓝 0) :=
    squeeze_zero_norm (fun p => cutStereo_horizontal_bound p i) (by simpa using hi.const_mul 2)
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · change Tendsto (fun p : PullSpace => (cutSpaceSquare p-1)/(1+cutSpaceSquare p))
      (coclosedCompact PullSpace) (𝓝 1)
    have H := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun p => by linarith : ∀ p, cutSpaceSquare p ≤ 1+cutSpaceSquare p)
      cutSpaceSquare_tendsto_atTop)
    have hc : Tendsto (fun _ : PullSpace => (1:ℝ)) (coclosedCompact PullSpace) (𝓝 1) :=
      tendsto_const_nhds
    have H' := hc.sub (H.const_mul 2)
    convert H' using 1
    · funext p
      have hp : 1+cutSpaceSquare p ≠ 0 := by linarith [cutSpaceSquare_nonneg p]
      show (cutSpaceSquare p-1)/(1+cutSpaceSquare p) = 1-2*(1+cutSpaceSquare p)⁻¹
      field_simp
      ring
    · norm_num

def cutStereoCompact (u : OnePoint PullSpace) : CutSphere :=
  u.elim cutNorth cutStereo

theorem cutStereoCompact_continuous : Continuous cutStereoCompact :=
  (OnePoint.continuous_iff _).mpr ⟨cutStereo_tendsto,cutStereo_continuous⟩

def cutStereoRead (v : CutSphere) : PullSpace :=
  pullPoint (v.1 0/(1-v.1 3)) (v.1 1/(1-v.1 3)) (v.1 2/(1-v.1 3))

theorem cutStereoRead_stereo (p : PullSpace) : cutStereoRead (cutStereo p) = p := by
  have h : 1+cutSpaceSquare p ≠ 0 := by linarith [cutSpaceSquare_nonneg p]
  have he : 1-(cutSpaceSquare p-1)/(1+cutSpaceSquare p) = 2/(1+cutSpaceSquare p) := by
    field_simp
    ring
  have hcoord (i : Fin 3) :
      (2*p i/(1+cutSpaceSquare p))/(1-(cutSpaceSquare p-1)/(1+cutSpaceSquare p)) = p i := by
    rw [he]
    field_simp
  funext i
  fin_cases i
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2

theorem cutStereo_ne_north (p : PullSpace) : cutStereo p ≠ cutNorth := by
  intro h
  have hl : (cutSpaceSquare p-1)/(1+cutSpaceSquare p) = 1 :=
    congrArg (fun t : CutSphere => t.val 3) h
  have hd : 0 < 1+cutSpaceSquare p := by linarith [cutSpaceSquare_nonneg p]
  rw [div_eq_iff hd.ne'] at hl
  linarith

theorem cutStereo_stereoRead {v : CutSphere} (h : v.val 3 ≠ 1) :
    cutStereo (cutStereoRead v) = v := by
  have hp : v.val 0^2+v.val 1^2+v.val 2^2+v.val 3^2=1 := v.2
  have he : cutSpaceSquare (cutStereoRead v) = (1+v.val 3)/(1-v.val 3) := by
    change (v.val 0/(1-v.val 3))^2+(v.val 1/(1-v.val 3))^2+
      (v.val 2/(1-v.val 3))^2 = _
    field_simp
    nlinarith
  have h₀ : 1-v.val 3 ≠ 0 := sub_ne_zero.mpr h.symm
  have hcoord (i : Fin 4) : 2*(v.val i/(1-v.val 3))/(1+cutSpaceSquare (cutStereoRead v)) =
      v.val i := by
    rw [he]
    field_simp
    ring
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2
  · change (cutSpaceSquare (cutStereoRead v)-1)/(1+cutSpaceSquare (cutStereoRead v)) = v.val 3
    rw [he]
    field_simp
    ring

theorem cutStereoCompact_bijective : Function.Bijective cutStereoCompact := by
  constructor
  · intro u v h
    cases u using OnePoint.rec <;> cases v using OnePoint.rec
    · rfl
    · exact (cutStereo_ne_north _ h.symm).elim
    · exact (cutStereo_ne_north _ h).elim
    · congr 1
      exact Function.LeftInverse.injective cutStereoRead_stereo h
  · intro v
    by_cases h : v.val 3 = 1
    · refine ⟨∞,?_⟩
      have hp : v.val 0^2+v.val 1^2+v.val 2^2+v.val 3^2=1 := v.2
      have hz (i : Fin 4) (hi : i ≠ 3) : v.val i = 0 := by
        fin_cases i <;> simp_all <;>
          nlinarith [sq_nonneg (v.val 0),sq_nonneg (v.val 1),sq_nonneg (v.val 2)]
      apply Subtype.ext
      funext i
      fin_cases i
      · exact (hz 0 (by decide)).symm
      · exact (hz 1 (by decide)).symm
      · exact (hz 2 (by decide)).symm
      · exact h.symm
    · exact ⟨(cutStereoRead v : OnePoint PullSpace),cutStereo_stereoRead h⟩

/-- Explicit stereographic coordinates for the one-point compactification. -/
def cutSphereHomeomorph : OnePoint PullSpace ≃ₜ CutSphere :=
  (show Continuous (Equiv.ofBijective cutStereoCompact cutStereoCompact_bijective) from
    cutStereoCompact_continuous).homeoOfEquivCompactToT2

end
end KnotRemanence
