module

public import KnotRemanence.ClosedSourceParameters
public import KnotRemanence.PolygonDisplacement
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any interval where the velocity is close to a fixed vector, every
chord approximates the corresponding constant-velocity displacement. -/
theorem chord_sub_velocity_bound (γ v : ℝ → E) (w : E)
    (hd : ∀ t, HasDerivAt γ (v t) t) {s t η : ℝ}
    (hclose : ∀ z ∈ uIcc s t, ‖v z-w‖ ≤ η) :
    ‖(γ t-γ s)-(t-s) • w‖ ≤ η * |t-s| := by
  let g := γ - fun x : ℝ => x • w
  have hg (x : ℝ) : HasDerivAt g (v x-w) x := by
    simpa using (hd x).sub ((hasDerivAt_id x).smul_const w)
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hg x).hasDerivWithinAt) hclose left_mem_uIcc right_mem_uIcc
  have he : g t-g s = (γ t-γ s)-(t-s) • w := by dsimp [g]; rw [sub_smul]; abel
  simpa only [he, Real.norm_eq_abs] using h

theorem exists_uniform_chord_velocity {L : ℝ} (hL : 0 < L) (v : ℝ → E)
    (hv : Continuous v) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ L/4 ∧
      ∀ s ∈ Icc (-L) (2*L), ∀ t ∈ Icc (-L) (2*L), |s-t| < δ → ‖v s-v t‖ ≤ η := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv.continuousOn) η hη
  refine ⟨min δ (L/4),lt_min hδ (by linarith),min_le_right _ _,?_⟩
  intro s hs t ht hst
  have hst' : dist s t < δ := by
    rw [Real.dist_eq]
    exact hst.trans_le (min_le_left _ _)
  exact le_of_lt (by simpa only [dist_eq_norm] using h s hs t ht hst')

def shortParameterDistance (L s t : ℝ) : ℝ := min |s-t| (L-|s-t|)

/-- A regular embedded periodic curve separates two parameters linearly
in their shorter distance around the parameter circle. -/
theorem periodic_chord_lower_bound {L : ℝ} (hL : 0 < L) (γ v : ℝ → E)
    (hper : Function.Periodic γ L) (hi : InjOn γ (Ico 0 L))
    (hd : ∀ t, HasDerivAt γ (v t) t) (hv : Continuous v)
    (hn : ∀ t, v t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      c * shortParameterDistance L s t ≤ ‖γ s-γ t‖ := by
  let I := Icc (0 : ℝ) L
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : Nonempty I := ⟨⟨0,le_rfl,hL.le⟩⟩
  obtain ⟨m,hm,hmv⟩ := continuous_norm_lower_bound (fun x : I => v x.val)
    (hv.comp continuous_subtype_val) (fun x => hn x.val)
  obtain ⟨δ,hδ,hδL,hu⟩ := exists_uniform_chord_velocity hL v hv (show 0 < m/2 by linarith)
  have local_lower (s : ℝ) (hs : s ∈ Icc 0 L) (z : ℝ) (hz : |z-s| < δ) :
      (m/2)*|z-s| ≤ ‖γ z-γ s‖ := by
    have hs' : s ∈ Icc (-L) (2*L) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hnear (x : ℝ) (hx : x ∈ uIcc s z) : |x-s| < δ := by
      rw [uIcc] at hx
      by_cases hsz : s ≤ z
      · rw [min_eq_left hsz,max_eq_right hsz] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr hsz)] at *
        linarith [hx.2]
      · have h := le_of_not_ge hsz
        rw [min_eq_right h,max_eq_left h] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr h)] at *
        linarith [hx.1]
    have hclose (x : ℝ) (hx : x ∈ uIcc s z) : ‖v x-v s‖ ≤ m/2 := by
      have hh := hnear x hx
      have hAbs := abs_lt.mp hh
      have hx' : x ∈ Icc (-L) (2*L) := ⟨by linarith [hs.1,hAbs.1],by linarith [hs.2,hAbs.2]⟩
      exact hu x hx' s hs' hh
    have herror := chord_sub_velocity_bound γ v (v s) hd hclose
    have hnorm : |z-s| * m ≤ ‖(z-s) • v s‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hmv ⟨s,hs⟩) (abs_nonneg _)
    have htriangle : ‖(z-s) • v s‖ ≤ ‖γ z-γ s‖ + ‖(γ z-γ s)-(z-s) • v s‖ := by
      have h := norm_sub_le (γ z-γ s) ((γ z-γ s)-(z-s) • v s)
      rwa [sub_sub_cancel] at h
    linarith
  let far : Set (ℝ × ℝ) := (I ×ˢ I) ∩ {p | δ ≤ shortParameterDistance L p.1 p.2}
  have hdcont : Continuous (fun p : ℝ × ℝ => shortParameterDistance L p.1 p.2) :=
    ((continuous_fst.sub continuous_snd).abs).min
      (continuous_const.sub ((continuous_fst.sub continuous_snd).abs))
  have hfar : IsCompact far := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const hdcont)
  have hfarN : far.Nonempty := by
    refine ⟨(0,L/2),⟨⟨⟨le_rfl,hL.le⟩,by constructor <;> linarith⟩,?_⟩⟩
    change δ ≤ min |0-L/2| (L-|0-L/2|)
    rw [abs_of_nonpos (by linarith : 0-L/2 ≤ 0)]
    exact le_min (by linarith) (by linarith)
  have hno (p : ℝ × ℝ) (hp : p ∈ far) : γ p.1 ≠ γ p.2 := by
    intro he
    have hs := hp.1.1
    have ht := hp.1.2
    have hdist : δ ≤ min |p.1-p.2| (L-|p.1-p.2|) := hp.2
    have hcut : γ L = γ 0 := by simpa using hper 0
    by_cases hsL : p.1 = L
    · by_cases htL : p.2 = L
      · rw [hsL,htL,sub_self,abs_zero] at hdist
        exact (not_le_of_gt hδ) (hdist.trans (min_le_left _ _))
      · rw [hsL,hcut] at he
        have hz := hi ⟨le_rfl,hL⟩ ⟨ht.1,lt_of_le_of_ne ht.2 htL⟩ he
        rw [hsL,← hz,sub_zero,abs_of_pos hL,sub_self] at hdist
        exact (not_le_of_gt hδ) (hdist.trans (min_le_right _ _))
    · by_cases htL : p.2 = L
      · rw [htL,hcut] at he
        have hz := hi ⟨hs.1,lt_of_le_of_ne hs.2 hsL⟩ ⟨le_rfl,hL⟩ he
        rw [hz,htL,zero_sub,abs_neg,abs_of_pos hL,sub_self] at hdist
        exact (not_le_of_gt hδ) (hdist.trans (min_le_right _ _))
      · have hz := hi ⟨hs.1,lt_of_le_of_ne hs.2 hsL⟩ ⟨ht.1,lt_of_le_of_ne ht.2 htL⟩ he
        rw [hz,sub_self,abs_zero] at hdist
        exact (not_le_of_gt hδ) (hdist.trans (min_le_left _ _))
  have hc : Continuous γ := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hc' : Continuous (fun p : ℝ × ℝ => ‖γ p.1-γ p.2‖) :=
    ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm
  obtain ⟨p,hp,hpmin⟩ := hfar.exists_isMinOn hfarN hc'.continuousOn
  let μ := ‖γ p.1-γ p.2‖
  have hμ : 0 < μ := norm_pos_iff.mpr (sub_ne_zero.mpr (hno p hp))
  let c := min (m/2) (μ/L)
  have hc0 : 0 < c := lt_min (by linarith) (div_pos hμ hL)
  have hcm : c ≤ m/2 := min_le_left _ _
  have hcμ : c ≤ μ/L := min_le_right _ _
  have forward (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      c*shortParameterDistance L s t ≤ ‖γ s-γ t‖ := by
    have he : shortParameterDistance L s t = min (t-s) (L-(t-s)) := by
      unfold shortParameterDistance
      rw [abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]
    have hnn : 0 ≤ shortParameterDistance L s t := by
      rw [he]
      exact le_min (sub_nonneg.mpr hst) (by linarith [hs.1,ht.2])
    by_cases hsmall : t-s < δ
    · have hl := local_lower s hs t (by rwa [abs_of_nonneg (sub_nonneg.mpr hst)])
      rw [abs_of_nonneg (sub_nonneg.mpr hst),norm_sub_rev] at hl
      exact (mul_le_mul hcm (he ▸ min_le_left _ _) hnn (by linarith)).trans hl
    by_cases hshort : L-(t-s) < δ
    · have hz : |t-L-s| = L-(t-s) := by
        rw [abs_of_nonpos (by linarith [ht.2,hs.1] : t-L-s ≤ 0)]
        ring
      have hl := local_lower s hs (t-L) (hz.symm ▸ hshort)
      have hper' : γ (t-L) = γ t := by simpa using (hper (t-L)).symm
      rw [hz,hper',norm_sub_rev] at hl
      exact (mul_le_mul hcm (he ▸ min_le_right _ _) hnn (by linarith)).trans hl
    have hmem : (s,t) ∈ far := ⟨⟨hs,ht⟩,by
      change δ ≤ shortParameterDistance L s t
      rw [he]
      exact le_min (le_of_not_gt hsmall) (le_of_not_gt hshort)⟩
    have hmin : μ ≤ ‖γ s-γ t‖ := hpmin hmem
    have hcL : c*L ≤ μ := (le_div_iff₀ hL).mp hcμ
    have hle : shortParameterDistance L s t ≤ L := by
      rw [he]
      exact (min_le_left _ _).trans (by linarith [hs.1,ht.2])
    exact ((mul_le_mul_of_nonneg_left hle hc0.le).trans hcL).trans hmin
  refine ⟨c,hc0,fun s hs t ht => ?_⟩
  rcases le_total s t with h | h
  · exact forward s t hs ht h
  · simpa only [shortParameterDistance, abs_sub_comm t s,norm_sub_rev (γ t) (γ s)] using
      forward t s ht hs h

end
end KnotRemanence
