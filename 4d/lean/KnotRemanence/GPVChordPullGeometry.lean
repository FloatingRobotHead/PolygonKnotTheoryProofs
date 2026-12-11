module

public import KnotRemanence.SmallAmbientMotion

@[expose] public section
namespace KnotRemanence

noncomputable section
open scoped NNReal

abbrev PullSpace := Fin 3 → ℝ

abbrev pullPoint (x y z : ℝ) : PullSpace := ![x,y,z]

/-- A piecewise linear window, with a plateau for radii greater than one. -/
def pullWindow (r x : ℝ) : ℝ := min 1 (max 0 (min (r+x) (r-x)))

theorem pullWindow_nonneg (r x : ℝ) : 0 ≤ pullWindow r x :=
  le_min zero_le_one (le_max_left _ _)

theorem pullWindow_le_one (r x : ℝ) : pullWindow r x ≤ 1 := min_le_left _ _

theorem pullWindow_lipschitz (r : ℝ) : LipschitzWith 1 (pullWindow r) := by
  have h₁ : LipschitzWith 1 (fun x : ℝ => r+x) := by
    simpa using (LipschitzWith.const r).add (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ))
  have h₂ : LipschitzWith 1 (fun x : ℝ => r-x) := by
    simpa using (LipschitzWith.const r).sub (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ))
  change LipschitzWith 1 (fun x : ℝ => min 1 (max 0 (min (r+x) (r-x))))
  simpa only [max_self] using ((h₁.min h₂).const_max 0).const_min 1

theorem pullWindow_eq_zero (r x : ℝ) (h : r ≤ |x|) : pullWindow r x = 0 := by
  unfold pullWindow
  have hh : min (r+x) (r-x) ≤ 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      exact (min_le_right _ _).trans (sub_nonpos.mpr h)
    · rw [abs_of_nonpos hx] at h
      exact (min_le_left _ _).trans (by linarith)
  rw [max_eq_left hh,min_eq_right zero_le_one]

theorem pullWindow_one_eq (x : ℝ) : pullWindow 1 x = max 0 (1-|x|) := by
  unfold pullWindow
  have he : min (1+x) (1-x) = 1-|x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx,min_eq_right (by linarith)]
    · rw [abs_of_nonpos hx,min_eq_left (by linarith)]
      ring
  rw [he,min_eq_right (max_le zero_le_one (by have := abs_nonneg x; linarith))]

theorem lipschitz_product_of_unit_bounds {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {a b : ℝ≥0} (hf : LipschitzWith a f) (hg : LipschitzWith b g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
    LipschitzWith (a+b) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_add,add_mul]
  have E : f x * g x - f y * g y = (f x-f y)*g x + f y*(g x-g y) := by ring
  have h₁ : |f x-f y| ≤ (a:ℝ)*dist x y := by simpa [Real.dist_eq] using hf.dist_le_mul x y
  have h₂ : |g x-g y| ≤ (b:ℝ)*dist x y := by simpa [Real.dist_eq] using hg.dist_le_mul x y
  rw [E]
  calc
    _ ≤ |(f x-f y)*g x|+|f y*(g x-g y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (bg x)).trans h₁)
        ((mul_le_of_le_one_left (abs_nonneg _) (bf y)).trans h₂)

def pullBump (z : ℝ) (p : PullSpace) : ℝ :=
  pullWindow 2 (p 0) * pullWindow 1 (p 1) * pullWindow 1 (p 2-z)

theorem pullBump_lipschitz (z : ℝ) : LipschitzWith 3 (pullBump z) := by
  have Hp (i : Fin 3) : LipschitzWith 1 (fun p : PullSpace => p i) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro p q
    simpa only [Pi.sub_apply, NNReal.coe_one,one_mul] using norm_le_pi_norm (p-q) i
  have hz : LipschitzWith 1 (fun p : PullSpace => p 2-z) := by
    simpa using (Hp 2).sub (LipschitzWith.const z)
  have H (r x : ℝ) : |pullWindow r x| ≤ 1 := by
    rw [abs_of_nonneg (pullWindow_nonneg r x)]
    exact pullWindow_le_one r x
  have hxy := lipschitz_product_of_unit_bounds ((pullWindow_lipschitz 2).comp (Hp 0))
    ((pullWindow_lipschitz 1).comp (Hp 1)) (fun p => H 2 (p 0)) (fun p => H 1 (p 1))
  have h := lipschitz_product_of_unit_bounds hxy ((pullWindow_lipschitz 1).comp hz)
    (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (H 1 (p 1))).trans (H 2 (p 0)))
    (fun p => H 1 (p 2-z))
  change LipschitzWith 3 (fun p : PullSpace =>
    pullWindow 2 (p 0) * pullWindow 1 (p 1) * pullWindow 1 (p 2-z))
  convert h using 1 <;> simp <;> norm_num

def pullDisplacement (z : ℝ) (t : unitInterval) (p : PullSpace) : PullSpace :=
  pullPoint ((t:ℝ)/8 * pullBump z p) 0 0

theorem pullDisplacement_continuous (z : ℝ) :
    Continuous (fun p : unitInterval × PullSpace => pullDisplacement z p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : unitInterval × PullSpace =>
      (p.1:ℝ)/8 * pullBump z p.2)
    exact (continuous_fst.subtype_val.div_const _).mul ((pullBump_lipschitz z).continuous.comp continuous_snd)
  · exact continuous_const
  · exact continuous_const

theorem pullDisplacement_lipschitz (z : ℝ) (t : unitInterval) :
    LipschitzWith (⟨3/8,by norm_num⟩ : ℝ≥0) (pullDisplacement z t) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro p q
  have ht : 0 ≤ (t:ℝ)/8 := div_nonneg t.property.1 (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · change ‖(t:ℝ)/8 * pullBump z p - (t:ℝ)/8 * pullBump z q‖ ≤ (3/8:ℝ)*‖p-q‖
    have he : (t:ℝ)/8 * pullBump z p - (t:ℝ)/8 * pullBump z q =
        (t:ℝ)/8 * (pullBump z p-pullBump z q) := by ring
    rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht]
    have h := (lipschitzWith_iff_norm_sub_le.mp (pullBump_lipschitz z) p q)
    rw [Real.norm_eq_abs] at h
    norm_num at h
    calc
      _ ≤ (t:ℝ)/8 * (3*‖p-q‖) := mul_le_mul_of_nonneg_left h ht
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg (p-q))]
  · change ‖(0:ℝ)-0‖ ≤ (3/8:ℝ)*‖p-q‖
    simp
  · change ‖(0:ℝ)-0‖ ≤ (3/8:ℝ)*‖p-q‖
    simp

/-- The local pull extends to an ambient isotopy of the whole space. -/
def chordPullIsotopy (z : ℝ) : AmbientIsotopy PullSpace :=
  smallDisplacementAmbientIsotopy (k := ⟨3/8,by norm_num⟩)
    (by change (3/8:ℝ) < 1; norm_num) (pullDisplacement z) (pullDisplacement_continuous z)
    (pullDisplacement_lipschitz z) (fun p => by
      ext i
      fin_cases i <;> simp [pullDisplacement])

theorem chordPull_fixed_outside (z : ℝ) (t : unitInterval) (p : PullSpace)
    (h : 2 ≤ |p 0| ∨ 1 ≤ |p 1| ∨ 1 ≤ |p 2-z|) :
    (chordPullIsotopy z).homeomorph t p = p := by
  change p + pullDisplacement z t p = p
  have hB : pullBump z p = 0 := by
    rcases h with h | h | h
    · simp [pullBump,pullWindow_eq_zero 2 _ h]
    · simp [pullBump,pullWindow_eq_zero 1 _ h]
    · simp [pullBump,pullWindow_eq_zero 1 _ h]
  ext i
  fin_cases i <;> simp [pullDisplacement,hB]

theorem chordPull_fixed_plane (z : ℝ) (hz : 1 ≤ |z|) (t : unitInterval) (x y : ℝ) :
    (chordPullIsotopy z).homeomorph t (pullPoint x y 0) = pullPoint x y 0 := by
  apply chordPull_fixed_outside z t
  right; right
  simpa using hz

def pullStrand (z t y : ℝ) : PullSpace :=
  pullPoint (-(1/16)+(t/8)*pullWindow 1 y) y z

theorem chordPull_moves_strand (z : ℝ) (t : unitInterval) (y : ℝ) :
    (chordPullIsotopy z).homeomorph t (pullStrand z 0 y) = pullStrand z t y := by
  have h₀ : pullStrand z 0 y = pullPoint (-(1/16)) y z := by simp [pullStrand]
  have h₁ : pullBump z (pullPoint (-(1/16)) y z) = pullWindow 1 y := by
    norm_num [pullBump,pullWindow]
  rw [h₀]
  change _ + pullDisplacement z t _ = pullStrand z t y
  ext i
  fin_cases i
  · change -(1/16)+(t:ℝ)/8*pullBump z (pullPoint (-(1/16)) y z) =
      -(1/16)+(t:ℝ)/8*pullWindow 1 y
    exact congrArg (fun a : ℝ => -(1/16)+(t:ℝ)/8*a) h₁
  · simp [pullDisplacement,pullStrand]
  · simp [pullDisplacement,pullStrand]

def pullProjection (p : PullSpace) : ℝ × ℝ := (p 0,p 1)

theorem pull_strand_crosses_first_axis (z t x y : ℝ) :
    pullProjection (pullStrand z t y) = (x,0) ↔
      y = 0 ∧ x = -(1/16)+t/8 := by
  change (-(1/16)+(t/8)*pullWindow 1 y,y) = (x,0) ↔ _
  constructor
  · intro h
    have hy := congrArg Prod.snd h
    have hx := congrArg Prod.fst h
    refine ⟨hy,?_⟩
    change -(1/16)+(t/8)*pullWindow 1 y = x at hx
    rw [show y = 0 from hy] at hx
    norm_num [pullWindow] at hx
    exact hx.symm
  · rintro ⟨rfl,rfl⟩
    norm_num [pullWindow]

theorem pull_strand_before_misses_second_axis (z y b : ℝ) :
    pullProjection (pullStrand z 0 y) ≠ (0,b) := by
  intro h
  have hh := congrArg Prod.fst h
  change -(1/16)+(0/8)*pullWindow 1 y = (0:ℝ) at hh
  norm_num at hh

theorem pull_strand_after_crosses_second_axis (z y b : ℝ) :
    pullProjection (pullStrand z 1 y) = (0,b) ↔
      b = y ∧ (y = -(1/2) ∨ y = 1/2) := by
  change (-(1/16)+(1/8)*pullWindow 1 y,y) = (0,b) ↔ _
  have hwind : pullWindow 1 y = 1/2 ↔ y = -(1/2) ∨ y = 1/2 := by
    rw [pullWindow_one_eq]
    constructor
    · intro h
      have h₁ : 0 < 1-|y| := by
        by_contra! h₁
        rw [max_eq_left h₁] at h
        norm_num at h
      rw [max_eq_right h₁.le] at h
      rcases le_total 0 y with hy | hy
      · right
        rw [abs_of_nonneg hy] at h
        linarith
      · left
        rw [abs_of_nonpos hy] at h
        linarith
    · rintro (rfl | rfl) <;> norm_num [abs_of_neg,abs_of_nonneg]
  constructor
  · intro h
    refine ⟨(congrArg Prod.snd h).symm,hwind.mp ?_⟩
    have hx := congrArg Prod.fst h
    dsimp only at hx
    linarith
  · rintro ⟨rfl,h⟩
    rw [hwind.mpr h]
    norm_num

/-- At nonzero height there is no spatial collision between the moving
strand and either of the fixed plane strands. -/
theorem pull_strand_disjoint_from_plane (z t y x b : ℝ) (hz : z ≠ 0) :
    pullStrand z t y ≠ pullPoint x b 0 :=
  fun h => hz (congrFun h 2)

/-- The before/after payload of the chart, in the order in which each
strand is traversed in the displayed coordinates. -/
theorem pull_packet_order (z : ℝ) :
    pullProjection (pullStrand z 0 0) = (-(1/16),0) ∧
    pullProjection (pullStrand z 1 0) = (1/16,0) ∧
    pullProjection (pullStrand z 1 (-(1/2))) = (0,-(1/2)) ∧
    pullProjection (pullStrand z 1 (1/2)) = (0,1/2) ∧
    (-(1/16):ℝ) < 0 ∧ (0:ℝ) < 1/16 ∧ (-(1/2):ℝ) < 0 ∧ (0:ℝ) < 1/2 := by
  refine ⟨?_,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · rw [pull_strand_crosses_first_axis]; norm_num
  · rw [pull_strand_crosses_first_axis]; norm_num
  · rw [pull_strand_after_crosses_second_axis]; simp
  · rw [pull_strand_after_crosses_second_axis]; simp

theorem pull_final_x_negative_half {z y : ℝ} (h₀ : -1 ≤ y) (h₁ : y ≤ 0) :
    pullStrand z 1 y 0 = 1/16+y/8 := by
  change -(1/16)+(1/8)*pullWindow 1 y = _
  rw [pullWindow_one_eq,abs_of_nonpos h₁, max_eq_right (by linarith : 0 ≤ 1- -y)]
  ring

theorem pull_final_x_positive_half {z y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) :
    pullStrand z 1 y 0 = 1/16-y/8 := by
  change -(1/16)+(1/8)*pullWindow 1 y = _
  rw [pullWindow_one_eq,abs_of_nonneg h₀,max_eq_right (by linarith : 0 ≤ 1-y)]
  ring

def pullPlaneDet (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1

/-- The two new crossings have opposite oriented signs. The determinant at
the old crossing is independent of the side used for the moving branch. -/
theorem pull_packet_oriented_determinants (a b c : ℝ) :
    pullPlaneDet (a,0) (c/8,c) = a*c ∧
    pullPlaneDet (a,0) (-(c/8),c) = a*c ∧
    pullPlaneDet (0,b) (c/8,c) = -(b*c/8) ∧
    pullPlaneDet (0,b) (-(c/8),c) = b*c/8 := by
  simp [pullPlaneDet,mul_div_assoc]

/-- Gluing the local isotopy to a fixed exterior requires only that the
exterior avoid the open support box. No topological move is assumed in this
theorem. The first two branches keep their original parametrizations. -/
theorem chordPull_glued_ambientRelated {X : Type*}
    (z : ℝ) (hz : 1 ≤ |z|) (outside : X → PullSpace)
    (h : ∀ v, 2 ≤ |outside v 0| ∨ 1 ≤ |outside v 1| ∨ 1 ≤ |outside v 2-z|) :
    AmbientRelated
      (fun i : (Fin 3 × ℝ) ⊕ X => i.elim
        (fun (b,y) => ![pullPoint y 0 0,pullPoint 0 y 0,pullStrand z 0 y] b) outside)
      (fun i : (Fin 3 × ℝ) ⊕ X => i.elim
        (fun (b,y) => ![pullPoint y 0 0,pullPoint 0 y 0,pullStrand z 1 y] b) outside) := by
  refine ⟨chordPullIsotopy z,?_⟩
  rintro (⟨b,y⟩ | v)
  · fin_cases b
    · exact chordPull_fixed_plane z hz 1 y 0
    · exact chordPull_fixed_plane z hz 1 0 y
    · exact chordPull_moves_strand z 1 y
  · exact chordPull_fixed_outside z 1 (outside v) (h v)

end
end KnotRemanence
