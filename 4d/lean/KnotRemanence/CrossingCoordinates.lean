module

public import KnotRemanence.CollisionSupport
public import KnotRemanence.PolygonDisplacement

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

abbrev Point3 := Fin 3 → ℝ

theorem continuous_scalarTriple {T : Type*} [TopologicalSpace T]
    {u v w : T → Point3} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t => scalarTriple (u t) (v t) (w t)) := by
  have h₁ (i : Fin 3) := (continuous_apply i).comp hu
  have h₂ (i : Fin 3) := (continuous_apply i).comp hv
  have h₃ (i : Fin 3) := (continuous_apply i).comp hw
  exact (((h₁ 0).mul (((h₂ 1).mul (h₃ 2)).sub ((h₂ 2).mul (h₃ 1)))).sub
    ((h₁ 1).mul (((h₂ 0).mul (h₃ 2)).sub ((h₂ 2).mul (h₃ 0))))).add
    ((h₁ 2).mul (((h₂ 0).mul (h₃ 1)).sub ((h₂ 1).mul (h₃ 0))))

theorem triple_crossProduct_pos (u v : Point3) (h : crossProduct u v ≠ 0) :
    0 < scalarTriple u v (crossProduct u v) := by
  have he : scalarTriple u v (crossProduct u v) =
      (crossProduct u v 0)^2 + (crossProduct u v 1)^2 + (crossProduct u v 2)^2 := by
    simp [scalarTriple,cross_apply]
    ring
  rw [he]
  obtain ⟨i,hi⟩ : ∃ i, crossProduct u v i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  fin_cases i <;> simp at hi <;> nlinarith [sq_pos_of_ne_zero hi,
    sq_nonneg (crossProduct u v 0),sq_nonneg (crossProduct u v 1),sq_nonneg (crossProduct u v 2)]

/-- Cramer's identity expressed using the three determinant numerators. -/
theorem triple_cramer (u v w N : Point3) :
    scalarTriple u v N • w =
      scalarTriple w v N • u + scalarTriple u w N • v + scalarTriple u v w • N := by
  funext i
  fin_cases i <;> simp [scalarTriple] <;> ring

theorem triple_cramer_div (u v w N : Point3) (h : scalarTriple u v N ≠ 0) :
    w = (scalarTriple w v N / scalarTriple u v N) • u +
      (scalarTriple u w N / scalarTriple u v N) • v +
      (scalarTriple u v w / scalarTriple u v N) • N := by
  have he := congrArg (fun q : Point3 => (scalarTriple u v N)⁻¹ • q) (triple_cramer u v w N)
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ h,one_smul,div_eq_inv_mul] using he

theorem triple_first_cramer (u v N : Point3) (s t : ℝ) :
    scalarTriple (s • u - t • v) v N = s * scalarTriple u v N := by
  simp only [scalarTriple,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem triple_second_cramer (u v N : Point3) (s t : ℝ) :
    scalarTriple u (s • u - t • v) N = -t * scalarTriple u v N := by
  simp only [scalarTriple,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The height numerator in crossing coordinates is the negative of the
oriented volume of the four endpoints. -/
theorem crossing_height_volume (A B C D : Point3) :
    scalarTriple (B-A) (D-C) (C-A) = -scalarTriple (B-A) (C-A) (D-A) := by
  simp only [scalarTriple,Pi.sub_apply]
  ring

/-- In a fixed projection along N the two edge interiors continue to cross.
The signed separation of the projected branches is the affine volume divided
by a positive continuous determinant. -/
theorem local_projected_crossing (A B C D : ℝ → Point3) (τ : ℝ)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    (s₀ t₀ : ℝ) (hs₀ : s₀ ∈ Ioo 0 1) (ht₀ : t₀ ∈ Ioo 0 1)
    (he : A τ + s₀ • (B τ-A τ) = C τ + t₀ • (D τ-C τ))
    (hcross : crossProduct (B τ-A τ) (D τ-C τ) ≠ 0) :
    ∃ (N : Point3) (s t h δ : ℝ → ℝ),
      N ≠ 0 ∧ N = crossProduct (B τ-A τ) (D τ-C τ) ∧ ContinuousAt s τ ∧ ContinuousAt t τ ∧ ContinuousAt h τ ∧
      Continuous δ ∧ s τ = s₀ ∧ t τ = t₀ ∧
      ∀ᶠ x in 𝓝 τ, s x ∈ Ioo 0 1 ∧ t x ∈ Ioo 0 1 ∧ 0 < δ x ∧
        A x + s x • (B x-A x) = C x + t x • (D x-C x) + h x • N ∧
        h x * δ x = scalarTriple (B x-A x) (C x-A x) (D x-A x) := by
  let U (x : ℝ) := B x-A x
  let V (x : ℝ) := D x-C x
  let W (x : ℝ) := C x-A x
  let N := crossProduct (U τ) (V τ)
  let δ (x : ℝ) := scalarTriple (U x) (V x) N
  let s (x : ℝ) := scalarTriple (W x) (V x) N / δ x
  let t (x : ℝ) := -(scalarTriple (U x) (W x) N / δ x)
  let h (x : ℝ) := -(scalarTriple (U x) (V x) (W x) / δ x)
  have hU : Continuous U := hB.sub hA
  have hV : Continuous V := hD.sub hC
  have hW : Continuous W := hC.sub hA
  have hδ : Continuous δ := continuous_scalarTriple hU hV continuous_const
  have hδτ : 0 < δ τ := triple_crossProduct_pos (U τ) (V τ) hcross
  have hss : ContinuousAt s τ :=
    (continuous_scalarTriple hW hV continuous_const).continuousAt.div hδ.continuousAt hδτ.ne'
  have htt : ContinuousAt t τ :=
    ((continuous_scalarTriple hU hW continuous_const).continuousAt.div hδ.continuousAt hδτ.ne').neg
  have hhh : ContinuousAt h τ :=
    ((continuous_scalarTriple hU hV hW).continuousAt.div hδ.continuousAt hδτ.ne').neg
  have hw : W τ = s₀ • U τ - t₀ • V τ := by
    change C τ-A τ = _
    change A τ + s₀ • U τ = C τ + t₀ • V τ at he
    linear_combination (norm := abel) -he
  have hs : s τ = s₀ := by
    unfold s
    rw [hw,triple_first_cramer]
    exact mul_div_cancel_right₀ _ hδτ.ne'
  have ht : t τ = t₀ := by
    unfold t
    rw [hw,triple_second_cramer]
    change -(-t₀ * δ τ / δ τ) = t₀
    rw [mul_div_cancel_right₀ _ hδτ.ne',neg_neg]
  refine ⟨N,s,t,h,δ,hcross,rfl,hss,htt,hhh,hδ,hs,ht,?_⟩
  have hsm : ∀ᶠ x in 𝓝 τ, s x ∈ Ioo 0 1 := hss (isOpen_Ioo.mem_nhds (hs ▸ hs₀))
  have htm : ∀ᶠ x in 𝓝 τ, t x ∈ Ioo 0 1 := htt (isOpen_Ioo.mem_nhds (ht ▸ ht₀))
  have hdm : ∀ᶠ x in 𝓝 τ, 0 < δ x := hδ.continuousAt (Ioi_mem_nhds hδτ)
  filter_upwards [hsm,htm,hdm] with x hsx htx hdx
  refine ⟨hsx,htx,hdx,?_,?_⟩
  · have hc := triple_cramer_div (U x) (V x) (W x) N hdx.ne'
    have hc₁ : C x-A x = s x • U x - t x • V x - h x • N := by
      change W x = _
      simpa only [s,t,h,δ,sub_eq_add_neg,neg_smul,neg_neg] using hc
    change A x+s x • U x = C x+t x • V x+h x • N
    linear_combination (norm := abel) -hc₁
  · unfold h
    rw [neg_mul,div_mul_cancel₀ _ hdx.ne']
    change -scalarTriple (B x-A x) (D x-C x) (C x-A x) = _
    rw [crossing_height_volume,neg_neg]

/-- A fixed axial projection has exactly one branch intersection whenever
the two projected edge directions are independent. Its two parameters and
its signed height are all unique. -/
theorem projected_crossing_coordinates_unique (A B C D N : Point3)
    (hδ : scalarTriple (B-A) (D-C) N ≠ 0) (s t h s' t' h' : ℝ)
    (he : A+s • (B-A) = C+t • (D-C)+h • N)
    (he' : A+s' • (B-A) = C+t' • (D-C)+h' • N) :
    s = s' ∧ t = t' ∧ h = h' := by
  let U := B-A
  let V := D-C
  have heq : s • U-t • V-h • N = s' • U-t' • V-h' • N := by
    change A+s • U = C+t • V+h • N at he
    change A+s' • U = C+t' • V+h' • N at he'
    linear_combination (norm := abel) he-he'
  have hcoord (r q z : ℝ) :
      scalarTriple (r • U-q • V-z • N) V N = r*scalarTriple U V N ∧
      scalarTriple U (r • U-q • V-z • N) N = -q*scalarTriple U V N ∧
      scalarTriple U V (r • U-q • V-z • N) = -z*scalarTriple U V N := by
    simp only [scalarTriple,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · ring
    constructor <;> ring
  have h₁ := congrArg (fun w => scalarTriple w V N) heq
  have h₂ := congrArg (fun w => scalarTriple U w N) heq
  have h₃ := congrArg (fun w => scalarTriple U V w) heq
  change scalarTriple (s • U-t • V-h • N) V N = _ at h₁
  change scalarTriple U (s • U-t • V-h • N) N = _ at h₂
  change scalarTriple U V (s • U-t • V-h • N) = _ at h₃
  rw [(hcoord s t h).1,(hcoord s' t' h').1] at h₁
  rw [(hcoord s t h).2.1,(hcoord s' t' h').2.1] at h₂
  rw [(hcoord s t h).2.2,(hcoord s' t' h').2.2] at h₃
  exact ⟨mul_right_cancel₀ hδ h₁,neg_injective (mul_right_cancel₀ hδ h₂),
    neg_injective (mul_right_cancel₀ hδ h₃)⟩

end
end KnotRemanence
