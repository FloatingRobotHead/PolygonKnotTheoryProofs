module

public import KnotRemanence.LongCutClock
public import KnotRemanence.LongCutAmbient
public import KnotRemanence.LongCutSigns

@[expose] public section
namespace KnotRemanence
open Set Filter Topology OnePoint
noncomputable section

/-- A closed parametrized arc after translating its marked cut to the
origin and making the local straight branch the first coordinate axis. -/
structure FlatCutCurve where
  curve : ℝ → PullSpace
  continuousOn : ContinuousOn curve (Icc 0 1)
  injectiveOn : Set.InjOn curve (Ioo 0 1)
  radius : ℝ
  radius_gt : 2 < radius
  start : ∀ s ∈ Icc 0 radius⁻¹, curve s = pullPoint s 0 0
  finish : ∀ s ∈ Icc (1-radius⁻¹) 1, curve s = pullPoint (s-1) 0 0
  offCut : ∀ s ∈ Ioo (0:ℝ) 1, 0 < cutPlaneSquare (curve s)

theorem FlatCutCurve.at_zero (A : FlatCutCurve) : A.curve 0 = 0 := by
  rw [A.start 0 ⟨le_rfl,inv_nonneg.mpr (by linarith [A.radius_gt])⟩]
  funext i
  fin_cases i <;> rfl

theorem FlatCutCurve.at_one (A : FlatCutCurve) : A.curve 1 = 0 := by
  rw [A.finish 1 ⟨by linarith [inv_nonneg.mpr (show 0 ≤ A.radius by linarith [A.radius_gt])],le_rfl⟩,
    sub_self]
  funext i
  fin_cases i <;> rfl

theorem FlatCutCurve.nonzero (A : FlatCutCurve) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    A.curve s ≠ 0 := by
  intro h
  have hp := A.offCut s hs
  rw [h] at hp
  norm_num [cutPlaneSquare] at hp

/-- A compact middle arc avoids the cut fiber, and the two tails have
height zero. Hence the whole input fits a cone of finite width. -/
theorem FlatCutCurve.exists_cone (A : FlatCutCurve) :
    ∃ C : ℝ, ∀ s ∈ Ioo (0:ℝ) 1, (A.curve s) 2^2 ≤ C^2*cutPlaneSquare (A.curve s) := by
  let a := A.radius⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith [A.radius_gt])
  have hb : a < 1/2 := by
    change A.radius⁻¹ < 1/2
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ (show 0 < A.radius by linarith [A.radius_gt])).mpr (by linarith [A.radius_gt])
  let M := Icc a (1-a)
  let f (s : ℝ) := (A.curve s) 2^2 / cutPlaneSquare (A.curve s)
  have hM : M ⊆ Ioo (0:ℝ) 1 := fun _ hs =>
    ⟨ha.trans_le hs.1,hs.2.trans_lt (sub_lt_self _ ha)⟩
  have hcont := A.continuousOn.mono (hM.trans Ioo_subset_Icc_self)
  have hcont_i (i : Fin 3) : ContinuousOn (fun s => (A.curve s) i) M :=
    (continuous_apply i).comp_continuousOn hcont
  have hf : ContinuousOn f M := ((hcont_i 2).pow 2).div
    (((hcont_i 0).pow 2).add ((hcont_i 1).pow 2))
    (fun s hs => (A.offCut s (hM hs)).ne')
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : a ≤ 1-a)) hf
  let C := max 1 (f m)
  have h1 : 1 ≤ C := le_max_left _ _
  have h2 : C ≤ C^2 := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr h1)]
  refine ⟨C,fun s hs => ?_⟩
  by_cases h : s ∈ M
  · have hle : f s ≤ C^2 := (hmax h : f s ≤ f m).trans ((le_max_right _ _).trans h2)
    exact (div_le_iff₀ (A.offCut s hs)).mp hle
  · by_cases ho : s < a
    · rw [A.start s ⟨hs.1.le,ho.le⟩]
      change 0^2 ≤ C^2*(s^2+0^2)
      norm_num only [zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hgt : 1-a < s := lt_of_not_ge (fun he => h ⟨le_of_not_gt ho,he⟩)
      rw [A.finish s ⟨hgt.le,hs.2.le⟩]
      change 0^2 ≤ C^2*((s-1)^2+0^2)
      norm_num only [zero_pow (by decide : 2 ≠ 0)]
      positivity

def FlatCutCurve.long (A : FlatCutCurve) (C : ℝ) (t : ℝ) : PullSpace :=
  cutInversion C (A.curve (longCutClock A.radius t))

theorem FlatCutCurve.long_continuous (A : FlatCutCurve) (C : ℝ) : Continuous (A.long C) := by
  have ht : MapsTo (longCutClock A.radius) univ (Icc (0:ℝ) 1) :=
    fun t _ => Ioo_subset_Icc_self (longCutClock_mem A.radius_gt t)
  have h := A.continuousOn.comp (longCutClock_continuous A.radius_gt).continuousOn ht
  apply continuousOn_univ.mp
  exact (cutInversion_continuousOn C).comp h (fun t _ => A.nonzero (longCutClock_mem A.radius_gt t))

theorem FlatCutCurve.long_injective (A : FlatCutCurve) (C : ℝ) :
    Function.Injective (A.long C) := by
  intro t u he
  apply (longCutClock_strictMono A.radius_gt).injective
  exact A.injectiveOn (longCutClock_mem A.radius_gt t) (longCutClock_mem A.radius_gt u)
    ((cutInversion_involutive C).injective he)

theorem FlatCutCurve.long_left_tail (A : FlatCutCurve) (C t : ℝ) (h : t ≤ -A.radius) :
    A.long C t = pullPoint t 0 0 := by
  have hs : longCutClock A.radius t ≤ A.radius⁻¹ := by
    have hh := (longCutClock_strictMono A.radius_gt).monotone h
    rw [longCutClock_left A.radius_gt le_rfl,inv_neg,neg_neg] at hh
    exact hh
  rw [FlatCutCurve.long,A.start _ ⟨(longCutClock_mem A.radius_gt t).1.le,hs⟩,
    cutInversion_on_axis,longCutClock_left A.radius_gt h,inv_neg,neg_neg,inv_inv]

theorem FlatCutCurve.long_right_tail (A : FlatCutCurve) (C t : ℝ) (h : A.radius ≤ t) :
    A.long C t = pullPoint t 0 0 := by
  have hs : 1-A.radius⁻¹ ≤ longCutClock A.radius t := by
    have hh := (longCutClock_strictMono A.radius_gt).monotone h
    rwa [longCutClock_right A.radius_gt le_rfl] at hh
  rw [FlatCutCurve.long,A.finish _ ⟨hs,(longCutClock_mem A.radius_gt t).2.le⟩,
    cutInversion_on_axis,longCutClock_right A.radius_gt h]
  have he : 1-t⁻¹-1 = -t⁻¹ := by ring
  rw [he,inv_neg,neg_neg,inv_inv]

theorem standard_long_closed_map (f : ℝ → PullSpace) (hf : Continuous f) (r : ℝ)
    (hleft : ∀ t ≤ -r, f t = pullPoint t 0 0)
    (hright : ∀ t ≥ r, f t = pullPoint t 0 0) : IsClosedMap f := by
  intro S hS
  let T := S ∩ (Iic (-r) ∪ Ici r)
  have hT : IsClosed T := hS.inter (isClosed_Iic.union isClosed_Ici)
  have he : f '' S = f '' (Icc (-r) r ∩ S) ∪ (fun t : ℝ => pullPoint t 0 0) '' T := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      by_cases h : t ∈ Icc (-r) r
      · exact Or.inl ⟨t,⟨h,ht⟩,rfl⟩
      · by_cases hc : t ≤ -r
        · exact Or.inr ⟨t,⟨ht,Or.inl hc⟩,(hleft t hc).symm⟩
        · have ht' : r ≤ t := le_of_lt (lt_of_not_ge (fun h' => h ⟨(lt_of_not_ge hc).le,h'⟩))
          exact Or.inr ⟨t,⟨ht,Or.inr ht'⟩,(hright t ht').symm⟩
    · rintro (⟨t,⟨_,ht⟩,rfl⟩ | ⟨t,⟨ht,hlo | hhi⟩,rfl⟩)
      · exact ⟨t,ht,rfl⟩
      · exact ⟨t,ht,hleft t hlo⟩
      · exact ⟨t,ht,hright t hhi⟩
  rw [he]
  apply (((isCompact_Icc.inter_right hS).image hf).isClosed).union
  have h : (fun t : ℝ => pullPoint t 0 0) '' T =
      (fun p : PullSpace => p 0) ⁻¹' T ∩
      (fun p : PullSpace => p 1) ⁻¹' {0} ∩ (fun p : PullSpace => p 2) ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨ht,rfl⟩,rfl⟩
    · rintro ⟨⟨h₀,h₁⟩,h₂⟩
      refine ⟨p 0,h₀,?_⟩
      funext i
      fin_cases i
      · rfl
      · exact h₁.symm
      · exact h₂.symm
  rw [h]
  exact ((hT.preimage (continuous_apply 0)).inter (isClosed_singleton.preimage
    (continuous_apply 1))).inter (isClosed_singleton.preimage (continuous_apply 2))

theorem FlatCutCurve.long_embedding (A : FlatCutCurve) (C : ℝ) : IsEmbedding (A.long C) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (A.long_continuous C) (A.long_injective C)
    (standard_long_closed_map _ (A.long_continuous C) A.radius
      (A.long_left_tail C) (A.long_right_tail C))).isEmbedding

/-- One explicit ambient isotopy takes the closed curve to the
compactified long curve, including the marked point at infinity. -/
theorem FlatCutCurve.closure_ambient (A : FlatCutCurve) (C : ℝ) :
    ∃ H : AmbientIsotopy (OnePoint PullSpace),
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (A.curve '' Icc 0 1) =
        insert ∞ (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  let H := cutAmbientIsotopy C
  refine ⟨H,?_⟩
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨s,hs,rfl⟩,rfl⟩,rfl⟩
    by_cases hi : s ∈ Ioo (0:ℝ) 1
    · have he := cutAmbient_finite C (A.nonzero hi)
      obtain ⟨t,ht⟩ := longCutClock_surjective A.radius_gt ⟨s,hi⟩
      have hst : longCutClock A.radius t = s := congrArg Subtype.val ht
      refine Or.inr ⟨A.long C t,⟨t,rfl⟩,?_⟩
      simp only [FlatCutCurve.long,hst]
      exact he.symm
    · have hh : s = 0 ∨ s = 1 := by
        by_contra! h
        exact hi ⟨lt_of_le_of_ne hs.1 h.1.symm,lt_of_le_of_ne hs.2 h.2⟩
      have hz : A.curve s = 0 := hh.elim (fun h => h ▸ A.at_zero) (fun h => h ▸ A.at_one)
      exact Or.inl (hz ▸ cutAmbient_origin C)
  · rintro (rfl | ⟨p,⟨t,rfl⟩,rfl⟩)
    · exact ⟨(A.curve 0 : OnePoint PullSpace),⟨A.curve 0,⟨0,by norm_num,rfl⟩,rfl⟩,
        A.at_zero ▸ cutAmbient_origin C⟩
    · let s := longCutClock A.radius t
      have hs := longCutClock_mem A.radius_gt t
      exact ⟨(A.curve s : OnePoint PullSpace),⟨A.curve s,⟨s,Ioo_subset_Icc_self hs,rfl⟩,rfl⟩,
        cutAmbient_finite C (A.nonzero hs)⟩

end
end KnotRemanence
