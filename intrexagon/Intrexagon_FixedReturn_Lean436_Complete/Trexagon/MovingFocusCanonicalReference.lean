import TrexagonCompat
import MovingFocusRelativeHeights
import MovingFocusRelativeBoundary

namespace Trefoil.MovingFocus
open Set
open scoped Topology

noncomputable def canonicalReturn (p₀ p₁ : ℂ) : C(Time,ℂ) :=
  ⟨fun t => (1-(t:ℝ)*(1-(t:ℝ))) • ((1-(t:ℝ)) • p₀+(t:ℝ) • p₁),by fun_prop⟩

@[simp] theorem canonicalReturn_zero (p₀ p₁ : ℂ) : canonicalReturn p₀ p₁ 0=p₀ := by
  simp [canonicalReturn]

@[simp] theorem canonicalReturn_one (p₀ p₁ : ℂ) : canonicalReturn p₀ p₁ 1=p₁ := by
  simp [canonicalReturn]

private theorem linear_segment_norm_le_one {p₀ p₁ : ℂ} (left : ‖p₀‖≤1) (right : ‖p₁‖≤1)
    (t : Time) : ‖(1-(t:ℝ)) • p₀+(t:ℝ) • p₁‖≤1 := by
  calc
    _ ≤ ‖(1-(t:ℝ)) • p₀‖+‖(t:ℝ) • p₁‖ := norm_add_le _ _
    _ = (1-(t:ℝ))*‖p₀‖+(t:ℝ)*‖p₁‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1]
    _ ≤ (1-(t:ℝ))*1+(t:ℝ)*1 :=
      add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left right t.2.1)
    _ = 1 := by ring

theorem canonicalReturn_interior {p₀ p₁ : ℂ} (left : ‖p₀‖≤1) (right : ‖p₁‖≤1)
    (t : Time) (zero : t≠0) (one : t≠1) : ‖canonicalReturn p₀ p₁ t‖<1 := by
  have tp : 0<(t:ℝ) := by
    by_contra! h
    exact zero (Subtype.ext (le_antisymm h t.2.1))
  have tl : (t:ℝ)<1 := by
    by_contra! h
    exact one (Subtype.ext (le_antisymm t.2.2 h))
  have shrink_non : 0≤1-(t:ℝ)*(1-(t:ℝ)) := by nlinarith [sq_nonneg (2*(t:ℝ)-1)]
  have shrink_lt : 1-(t:ℝ)*(1-(t:ℝ))<1 := by nlinarith [mul_pos tp (sub_pos.mpr tl)]
  change ‖(1-(t:ℝ)*(1-(t:ℝ))) • ((1-(t:ℝ)) • p₀+(t:ℝ) • p₁)‖<1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg shrink_non]
  exact (mul_le_mul_of_nonneg_left (linear_segment_norm_le_one left right t) shrink_non).trans_lt
    (by simpa only [mul_one] using! shrink_lt)

noncomputable def ReturnedArcData.withCanonicalReference
    (h : C(Time,Time)) (p : C(Time,ℂ)) (mono : StrictMono h)
    (hzero : h 0=0) (hone : h 1=1)
    (pzero : ‖p 0‖≤1) (pone : ‖p 1‖≤1)
    (inside : ∀ t : Time, t≠0 → t≠1 → ‖p t‖<1) : ReturnedArcData where
  h := h
  k := ContinuousMap.id Time
  p := p
  q := canonicalReturn (p 0) (p 1)
  strict_h := mono
  strict_k := fun _ _ lt => lt
  h_zero := hzero
  h_one := hone
  k_zero := rfl
  k_one := rfl
  same_zero := (canonicalReturn_zero _ _).symm
  same_one := (canonicalReturn_one _ _).symm
  interior := fun t ht0 ht1 => ⟨inside t ht0 ht1,canonicalReturn_interior pzero pone t ht0 ht1⟩

theorem returned_arc_data_of_height {f : ℝ → ℝ}
    (cont : ContinuousOn f (Icc (0:ℝ) 2)) (mono : StrictMonoOn f (Icc (0:ℝ) 2))
    (p : C(Time,ℂ)) (pzero : ‖p 0‖≤1) (pone : ‖p 1‖≤1)
    (inside : ∀ t : Time, t≠0 → t≠1 → ‖p t‖<1) :
    ∃ A : ReturnedArcData,
      (∀ u : Time, A.source (f 0) (f 2) u = (f (2*(u:ℝ)),p u)) ∧
      (∀ u : Time, A.target (f 0) (f 2) u =
        (f 0+(f 2-f 0)*(u:ℝ),canonicalReturn (p 0) (p 1) u)) ∧
      A.p=p ∧ A.q=canonicalReturn (p 0) (p 1) := by
  obtain ⟨h,mh,hzero,hone,formula,_⟩ := normalize_returned_height cont mono
  let A := ReturnedArcData.withCanonicalReference h p mh hzero hone pzero pone inside
  have dp : f 2-f 0≠0 := (sub_pos.mpr (mono ⟨le_rfl,by norm_num⟩
    ⟨by norm_num,le_rfl⟩ (by norm_num))).ne'
  refine ⟨A,?_,fun _ => rfl,rfl,rfl⟩
  intro u
  apply Prod.ext
  · change f 0+(f 2-f 0)*(h u:ℝ)=f (2*(u:ℝ))
    rw [formula]
    field_simp <;> ring
  · rfl

end Trefoil.MovingFocus
