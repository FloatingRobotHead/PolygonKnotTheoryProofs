module

public import KnotRemanence.ChordApproximationBounds
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gridPolyline (p : ℕ → E) (h t : ℝ) : E :=
  let k := ⌊t/h⌋₊
  AffineMap.lineMap (p k) (p (k+1)) ((t-(k:ℝ)*h)/h)

def uniformChord (γ : ℝ → E) (h : ℝ) : ℝ → E :=
  gridPolyline (fun k => γ ((k:ℝ)*h)) h

theorem gridPolyline_at_mesh (p : ℕ → E) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    gridPolyline p h ((k:ℝ)*h) = p k := by
  unfold gridPolyline
  rw [mul_div_cancel_right₀ _ hh.ne',Nat.floor_natCast]
  simp

theorem uniformChord_at_mesh (γ : ℝ → E) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    uniformChord γ h ((k:ℝ)*h) = γ ((k:ℝ)*h) := gridPolyline_at_mesh _ hh k

theorem gridPolyline_on_cell (p : ℕ → E) {h t : ℝ} (hh : 0 < h) (k : ℕ)
    (ht : t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h)) :
    gridPolyline p h t = AffineMap.lineMap (p k) (p (k+1)) ((t-(k:ℝ)*h)/h) := by
  obtain hlt | rfl := lt_or_eq_of_le ht.2
  · have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans ht.1
    have hk : ⌊t/h⌋₊ = k := (Nat.floor_eq_iff (div_nonneg ht0 hh.le)).mpr
      ⟨(le_div_iff₀ hh).mpr ht.1,(div_lt_iff₀ hh).mpr (by simpa using hlt)⟩
    unfold gridPolyline
    rw [hk]
  · rw [gridPolyline_at_mesh p hh (k+1)]
    have h : (((k+1:ℕ):ℝ)*h-(k:ℝ)*h)/h = 1 := by
      apply (div_eq_iff hh.ne').mpr
      push_cast
      ring
    rw [h,AffineMap.lineMap_apply_one]

theorem uniformChord_on_cell (γ : ℝ → E) {h t : ℝ} (hh : 0 < h) (k : ℕ)
    (ht : t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h)) :
    uniformChord γ h t =
      AffineMap.lineMap (γ ((k:ℝ)*h)) (γ ((k+1:ℕ)*h)) ((t-(k:ℝ)*h)/h) :=
  gridPolyline_on_cell _ hh k ht

/-- An estimate on every cell glues across the lattice by splitting at
the first common grid endpoint. -/
theorem grid_norm_sub_bound (f : ℝ → E) (h : ℝ) (hh : 0 < h) (n : ℕ) (C : ℝ)
    (hcell : ∀ k < n, ∀ s ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h),
      ∀ t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h), ‖f t-f s‖ ≤ C*|t-s|) :
    ∀ s ∈ Icc 0 ((n:ℝ)*h), ∀ t ∈ Icc 0 ((n:ℝ)*h), ‖f t-f s‖ ≤ C*|t-s| := by
  induction n with
  | zero =>
    intro s hs t ht
    have h₀ : s = 0 := by simpa using hs
    have h₁ : t = 0 := by simpa using ht
    simp [h₀,h₁]
  | succ n ih =>
    let b := (n:ℝ)*h
    have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hbn : b ≤ ((n+1:ℕ):ℝ)*h := by push_cast; nlinarith
    have hsub (k : ℕ) (hk : k < n) := hcell k (by omega)
    have hpiece := ih hsub
    have forward (s t : ℝ) (hs : s ∈ Icc 0 (((n+1:ℕ):ℝ)*h))
        (ht : t ∈ Icc 0 (((n+1:ℕ):ℝ)*h)) (he : s ≤ t) :
        ‖f t-f s‖ ≤ C*|t-s| := by
      by_cases ht' : t ≤ b
      · exact hpiece s ⟨hs.1,he.trans ht'⟩ t ⟨ht.1,ht'⟩
      by_cases hs' : b ≤ s
      · exact hcell n (by omega) s ⟨hs',hs.2⟩ t ⟨hs'.trans he,ht.2⟩
      have hs₀ := le_of_not_ge hs'
      have ht₀ := le_of_not_ge ht'
      have h₁ := hpiece s ⟨hs.1,hs₀⟩ b ⟨hb,le_rfl⟩
      have h₂ := hcell n (by omega) b ⟨le_rfl,hbn⟩ t ⟨ht₀,ht.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs₀)] at h₁
      rw [abs_of_nonneg (sub_nonneg.mpr ht₀)] at h₂
      rw [abs_of_nonneg (sub_nonneg.mpr he)]
      have heq : f t-f s = (f t-f b)+(f b-f s) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    intro s hs t ht
    rcases le_total s t with h | h
    · exact forward s t hs ht h
    · simpa only [norm_sub_rev (f s) (f t),abs_sub_comm s t] using forward t s ht hs h

/-- The derivative of the affine chord is its secant slope. On a short
interval the mean-value estimate bounds its difference from the velocity. -/
theorem uniformChord_error_on_cell (γ v : ℝ → E) (hd : ∀ t, HasDerivAt γ (v t) t)
    (h η : ℝ) (hh : 0 < h) (k : ℕ)
    (hclose : ∀ z ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h), ‖v z-v ((k:ℝ)*h)‖ ≤ η)
    (s t : ℝ) (hs : s ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h))
    (ht : t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h)) :
    ‖(uniformChord γ h t-γ t)-(uniformChord γ h s-γ s)‖ ≤ (2*η)*|t-s| := by
  let a := (k:ℝ)*h
  let b := ((k+1:ℕ):ℝ)*h
  have hab : b-a = h := by dsimp [a,b]; push_cast; ring
  have hab' : a ≤ b := by linarith
  let w := h⁻¹ • (γ b-γ a)
  have hsec : ‖w-v a‖ ≤ η := by
    have he := chord_sub_velocity_bound γ v (v a) hd (s := a) (t := b)
      (by rwa [uIcc_of_le hab'])
    rw [hab,abs_of_pos hh] at he
    have hw : w-v a = h⁻¹ • ((γ b-γ a)-h • v a) := by
      unfold w
      simp only [smul_sub,smul_smul,inv_mul_cancel₀ hh.ne',one_smul]
    rw [hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hh.le)]
    exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hh.le)).trans_eq
      (by field_simp)
  let f := fun x : ℝ => γ a+(x-a) • w
  have hf (x : ℝ) : HasDerivAt f w x := by
    have h₁ : HasDerivAt (fun t : ℝ => t-a) 1 x := by
      simpa using (hasDerivAt_id x).sub_const a
    simpa only [one_smul,f] using (h₁.smul_const w).const_add (γ a)
  have heq (x : ℝ) (hx : x ∈ Icc a b) : uniformChord γ h x = f x := by
    rw [uniformChord_on_cell γ hh k hx,AffineMap.lineMap_apply_module']
    unfold f w
    rw [smul_smul,div_eq_mul_inv,add_comm]
  let g := f - γ
  have hg (x : ℝ) : HasDerivAt g (w-v x) x := (hf x).sub (hd x)
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : ‖w-v x‖ ≤ 2*η := by
    calc
      _ = ‖(w-v a)+(v a-v x)‖ := by congr 1; abel
      _ ≤ ‖w-v a‖+‖v a-v x‖ := norm_add_le _ _
      _ ≤ 2*η := by rw [norm_sub_rev (v a) (v x)]; linarith [hclose x hx]
  rw [heq t ht,heq s hs,← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hg x).hasDerivWithinAt) hbound hs ht

theorem gridPolyline_sub_bound (p q : ℕ → E) {h : ℝ} (hh : 0 < h) (n : ℕ) (ε : ℝ)
    (he : ∀ i ≤ n, ‖p i-q i‖ ≤ ε) :
    ∀ s ∈ Icc 0 ((n:ℝ)*h), ∀ t ∈ Icc 0 ((n:ℝ)*h),
      ‖(gridPolyline p h t-gridPolyline q h t)-(gridPolyline p h s-gridPolyline q h s)‖ ≤
        (2*ε/h)*|t-s| := by
  apply grid_norm_sub_bound _ h hh n (2*ε/h)
  intro k hk s hs t ht
  have hf : ∀ u ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h),
      gridPolyline p h u-gridPolyline q h u =
        (p k-q k)+((u-(k:ℝ)*h)/h) • ((p (k+1)-q (k+1))-(p k-q k)) := by
    intro u hu
    rw [gridPolyline_on_cell p hh k hu,gridPolyline_on_cell q hh k hu,
      AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module']
    simp only [smul_sub]
    abel
  rw [hf t ht,hf s hs]
  have heq : (p k-q k+((t-(k:ℝ)*h)/h) • (p (k+1)-q (k+1)-(p k-q k))) -
      (p k-q k+((s-(k:ℝ)*h)/h) • (p (k+1)-q (k+1)-(p k-q k))) =
      ((t-s)/h) • (p (k+1)-q (k+1)-(p k-q k)) := by
    have h : (t-(k:ℝ)*h)/h-(s-(k:ℝ)*h)/h = (t-s)/h := by
      rw [← sub_div]
      congr 1
      ring
    rw [← h,sub_smul]
    abel
  rw [heq,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hh]
  simp only [div_mul_eq_mul_div]
  have hq : ‖(p (k+1)-q (k+1))-(p k-q k)‖ ≤ 2*ε :=
    (norm_sub_le _ _).trans (by linarith [he k hk.le,he (k+1) (by omega)])
  apply (div_le_div_iff_of_pos_right hh).mpr
  simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hq (abs_nonneg (t-s)))

theorem periodic_error_bound {L : ℝ} (f : ℝ → E) (hf : f 0 = f L) {C : ℝ}
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ‖f t-f s‖ ≤ C*|t-s|) (hC : 0 ≤ C)
    (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) :
    ‖f s-f t‖ ≤ C * shortParameterDistance L s t := by
  have hL : 0 ≤ L := hs.1.trans hs.2
  have forward (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hle : s ≤ t) :
      ‖f s-f t‖ ≤ C*shortParameterDistance L s t := by
    unfold shortParameterDistance
    rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub,mul_min_of_nonneg _ _ hC]
    apply le_min
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hle),norm_sub_rev (f t) (f s)] using h s hs t ht
    · have h₀ := h 0 ⟨le_rfl,hL⟩ s hs
      have h₁ := h t ht L ⟨hL,le_rfl⟩
      rw [sub_zero,abs_of_nonneg hs.1] at h₀
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2),← hf] at h₁
      have he : f s-f t = (f s-f 0)+(f 0-f t) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (by linarith)
  rcases le_total s t with he | he
  · exact forward s t hs ht he
  · simpa only [shortParameterDistance,abs_sub_comm t s,norm_sub_rev (f t) (f s)] using
      forward t s ht hs he

end
end KnotRemanence
