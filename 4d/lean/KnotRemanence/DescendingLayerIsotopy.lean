module

public import KnotRemanence.DescendingLiftIsotopy

@[expose] public section
namespace KnotRemanence

open Set Topology Filter
noncomputable section

/-- The factor is zero on the stationary half-plane and one at the
moving point. The range also bounds the motion at a layer boundary. -/
def layerRamp (a x : ℝ) : ℝ := max 0 (min 1 (x / a))

theorem layerRamp_bounds (a x : ℝ) : 0 ≤ layerRamp a x ∧ layerRamp a x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem layerRamp_of_nonpos {a x : ℝ} (ha : 0 ≤ a) (hx : x ≤ 0) :
    layerRamp a x = 0 := by
  unfold layerRamp
  rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hx ha))]

theorem layerRamp_of_middle {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) :
    layerRamp a x = x / a := by
  simp [layerRamp,min_eq_right ((div_le_one ha).mpr hxa),
    max_eq_right (div_nonneg hx ha.le)]

theorem layerRamp_of_le {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    layerRamp a x = 1 := by
  have h : 1 ≤ x / a := (le_div_iff₀ ha).mpr (by simpa using hx)
  simp [layerRamp,min_eq_left h]

/-- A positive displacement map stays invertible: between zero and the
moving point it dilates, and beyond the moving point it translates. -/
def layerAbscissa (a b x : ℝ) : ℝ := x + (b-a) * layerRamp a x

theorem layerAbscissa_preserves_ramp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    layerRamp b (layerAbscissa a b x) = layerRamp a x := by
  by_cases hx : x ≤ 0
  · have h := layerRamp_of_nonpos ha.le hx
    rw [layerAbscissa,h,mul_zero,add_zero,layerRamp_of_nonpos hb.le hx]
  by_cases hxa : x ≤ a
  · have hx₀ : 0 ≤ x := by linarith
    have he : layerAbscissa a b x = b*(x/a) := by
      rw [layerAbscissa,layerRamp_of_middle ha hx₀ hxa]
      field_simp
      ring
    have hnonneg := mul_nonneg hb.le (div_nonneg hx₀ ha.le)
    have hle : b*(x/a) ≤ b := by
      simpa using mul_le_mul_of_nonneg_left ((div_le_one ha).mpr hxa) hb.le
    rw [he,layerRamp_of_middle hb hnonneg hle,layerRamp_of_middle ha hx₀ hxa]
    exact mul_div_cancel_left₀ _ hb.ne'
  · have he : a ≤ x := by linarith
    rw [layerAbscissa,layerRamp_of_le ha he,mul_one,layerRamp_of_le hb (by linarith)]

/-- A bounded ramp multiplied by a displacement that vanishes where
the ramp's width vanishes is continuous, including at a collapsed layer. -/
theorem continuous_layerDisplacement {T : Type*} [TopologicalSpace T]
    (a x δ : T → ℝ) (ha : Continuous a) (hx : Continuous x) (hδ : Continuous δ)
    (hzero : ∀ t, a t = 0 → δ t = 0) :
    Continuous (fun t => δ t * layerRamp (a t) (x t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : a t = 0
  · have hz := hzero t h
    change Tendsto (fun s => δ s * layerRamp (a s) (x s)) (𝓝 t)
      (𝓝 (δ t * layerRamp (a t) (x t)))
    rw [hz,zero_mul]
    apply squeeze_zero_norm (a := fun s => ‖δ s‖)
    · intro s
      rw [norm_mul]
      have hr := layerRamp_bounds (a s) (x s)
      simpa using mul_le_mul_of_nonneg_left
        (show ‖layerRamp (a s) (x s)‖ ≤ 1 from by
          simpa only [Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2) (norm_nonneg (δ s))
    · have hc : ContinuousAt δ t := hδ.continuousAt
      have hlim : Tendsto (fun s => ‖δ s‖) (𝓝 t) (𝓝 ‖δ t‖) := hc.norm
      rwa [hz,norm_zero] at hlim
  · unfold layerRamp
    exact hδ.continuousAt.mul (continuousAt_const.max
      (continuousAt_const.min (hx.continuousAt.div ha.continuousAt h)))

/-- At height z, carry the distinguished point ((a(z), y)) to
((b(z), y + δ(z))), fixing the half-space (x ≤ 0). -/
def layerMap (a b δ : ℝ → ℝ) (p : PullSpace) : PullSpace :=
  pullPoint (layerAbscissa (a (p 2)) (b (p 2)) (p 0))
    (p 1 + δ (p 2) * layerRamp (a (p 2)) (p 0)) (p 2)

theorem layerMap_continuous {T : Type*} [TopologicalSpace T]
    (a b δ : T → ℝ) (p : T → PullSpace)
    (ha : Continuous a) (hb : Continuous b) (hδ : Continuous δ) (hp : Continuous p)
    (hzero : ∀ t, a t = 0 → b t = 0 ∧ δ t = 0) :
    Continuous (fun t => pullPoint (layerAbscissa (a t) (b t) (p t 0))
      (p t 1 + δ t * layerRamp (a t) (p t 0)) (p t 2)) := by
  have h (i : Fin 3) : Continuous (fun t => p t i) := (continuous_apply i).comp hp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (h 0).add (continuous_layerDisplacement _ _ _ ha (h 0) (hb.sub ha)
      (fun t ht => by simp [ht,(hzero t ht).1]))
  · exact (h 1).add (continuous_layerDisplacement _ _ _ ha (h 0) hδ
      (fun t ht => (hzero t ht).2))
  · exact h 2

theorem layerMap_fixed {a b δ : ℝ → ℝ} (p : PullSpace)
    (h : (p 0 ≤ 0 ∧ 0 ≤ a (p 2)) ∨ (a (p 2) = b (p 2) ∧ δ (p 2) = 0)) :
    layerMap a b δ p = p := by
  rcases h with ⟨hx,ha⟩ | ⟨he,hδ⟩
  · have hr := layerRamp_of_nonpos ha hx
    simpa [layerMap,layerAbscissa,hr,pullProjection] using pullPoint_of_pullProjection p
  · simpa [layerMap,layerAbscissa,he,hδ,pullProjection] using pullPoint_of_pullProjection p

theorem layerMap_inverse {a b δ : ℝ → ℝ} (p : PullSpace)
    (h : (0 < a (p 2) ∧ 0 < b (p 2)) ∨ (a (p 2) = b (p 2) ∧ δ (p 2) = 0)) :
    layerMap b a (fun z => -δ z) (layerMap a b δ p) = p := by
  rcases h with ⟨ha,hb⟩ | ⟨he,hd⟩
  · have hr := layerAbscissa_preserves_ramp ha hb (p 0)
    calc
      _ = pullPoint (p 0) (p 1) (p 2) := by
        change pullPoint
          (layerAbscissa (b (p 2)) (a (p 2)) (layerAbscissa (a (p 2)) (b (p 2)) (p 0)))
          (p 1 + δ (p 2) * layerRamp (a (p 2)) (p 0) +
            -δ (p 2) * layerRamp (b (p 2)) (layerAbscissa (a (p 2)) (b (p 2)) (p 0))) (p 2)
          = pullPoint (p 0) (p 1) (p 2)
        change pullPoint
          (layerAbscissa (a (p 2)) (b (p 2)) (p 0) + (a (p 2)-b (p 2)) *
            layerRamp (b (p 2)) (layerAbscissa (a (p 2)) (b (p 2)) (p 0)))
          (p 1 + δ (p 2) * layerRamp (a (p 2)) (p 0) +
            -δ (p 2) * layerRamp (b (p 2)) (layerAbscissa (a (p 2)) (b (p 2)) (p 0))) (p 2)
          = pullPoint (p 0) (p 1) (p 2)
        rw [hr]
        unfold layerAbscissa
        congr 1 <;> ring
      _ = p := pullPoint_of_pullProjection p
  · rw [layerMap_fixed p (Or.inr ⟨he,hd⟩)]
    exact layerMap_fixed p (Or.inr ⟨he.symm,by simp [hd]⟩)

def layerHomeomorph (a b δ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hδ : Continuous δ)
    (hs : ∀ z, (0 < a z ∧ 0 < b z) ∨ (a z = b z ∧ δ z = 0)) :
    PullSpace ≃ₜ PullSpace where
  toFun := layerMap a b δ
  invFun := layerMap b a (fun z => -δ z)
  left_inv p := layerMap_inverse p (hs (p 2))
  right_inv p := by
    have h := layerMap_inverse (a := b) (b := a) (δ := fun z => -δ z) p (by
      rcases hs (p 2) with ⟨ha,hb⟩ | ⟨he,hd⟩
      · exact Or.inl ⟨hb,ha⟩
      · exact Or.inr ⟨he.symm,by simp [hd]⟩)
    simpa using h
  continuous_toFun := layerMap_continuous _ _ _ _
    (ha.comp (continuous_apply 2)) (hb.comp (continuous_apply 2))
    (hδ.comp (continuous_apply 2)) continuous_id (fun p hp => by
      rcases hs (p 2) with ⟨hh,_⟩ | ⟨he,hd⟩
      · exact (hh.ne' hp).elim
      · exact ⟨he ▸ hp,hd⟩)
  continuous_invFun := layerMap_continuous _ _ _ _
    (hb.comp (continuous_apply 2)) (ha.comp (continuous_apply 2))
    (hδ.neg.comp (continuous_apply 2)) continuous_id (fun p hp => by
      rcases hs (p 2) with ⟨_,hh⟩ | ⟨he,hd⟩
      · exact (hh.ne' hp).elim
      · exact ⟨he.symm ▸ hp,by simp [hd]⟩)

def layerTarget (a b : ℝ → ℝ) (t : unitInterval) (z : ℝ) : ℝ :=
  (1-(t:ℝ))*a z+(t:ℝ)*b z

theorem layerTarget_pos {a b : ℝ → ℝ} (t : unitInterval) {z : ℝ}
    (ha : 0 < a z) (hb : 0 < b z) : 0 < layerTarget a b t z := by
  unfold layerTarget
  by_cases ht : (t:ℝ) = 1
  · simp [ht,hb]
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.2.2 ht)) ha)
      (mul_nonneg t.2.1 hb.le)

theorem layerTarget_same {a b : ℝ → ℝ} (t : unitInterval) {z : ℝ}
    (h : a z = b z) : layerTarget a b t z = a z := by
  rw [layerTarget,← h]
  ring

def layerIsotopy (a b δ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hδ : Continuous δ)
    (hs : ∀ z, (0 < a z ∧ 0 < b z) ∨ (a z = b z ∧ δ z = 0)) :
    AmbientIsotopy PullSpace := by
  have htarget (t : unitInterval) : Continuous (layerTarget a b t) :=
    (ha.const_mul _).add (hb.const_mul _)
  have hsz (t : unitInterval) (z : ℝ) :
      (0 < a z ∧ 0 < layerTarget a b t z) ∨
        (a z = layerTarget a b t z ∧ (t:ℝ)*δ z = 0) := by
    rcases hs z with ⟨ha,hb⟩ | ⟨he,hd⟩
    · exact Or.inl ⟨ha,layerTarget_pos t ha hb⟩
    · exact Or.inr ⟨(layerTarget_same t he).symm,by rw [hd,mul_zero]⟩
  let H (t : unitInterval) := layerHomeomorph a (layerTarget a b t) (fun z => (t:ℝ)*δ z)
    ha (htarget t) (hδ.const_mul _) (hsz t)
  have htime : Continuous (fun p : unitInterval × PullSpace => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : unitInterval × PullSpace => p.2 2) :=
    (continuous_apply 2).comp continuous_snd
  have hb' : Continuous (fun p : unitInterval × PullSpace => layerTarget a b p.1 (p.2 2)) :=
    ((continuous_const.sub htime).mul (ha.comp hz)).add (htime.mul (hb.comp hz))
  have hδ' : Continuous (fun p : unitInterval × PullSpace => (p.1:ℝ)*δ (p.2 2)) :=
    htime.mul (hδ.comp hz)
  exact {
    homeomorph := H
    continuous := layerMap_continuous _ _ _ _ (ha.comp hz) hb' hδ' continuous_snd
      (fun p h => by
        rcases hsz p.1 (p.2 2) with ⟨hh,_⟩ | ⟨he,hd⟩
        · exact (hh.ne' h).elim
        · exact ⟨he ▸ h,hd⟩)
    continuous_symm := layerMap_continuous _ _ _ _ hb' (ha.comp hz) hδ'.neg continuous_snd
      (fun p h => by
        rcases hsz p.1 (p.2 2) with ⟨_,hh⟩ | ⟨he,hd⟩
        · exact (hh.ne' h).elim
        · exact ⟨he.symm ▸ h,by simp [hd]⟩)
    start := by
      apply Homeomorph.ext
      intro p
      change layerMap a (layerTarget a b 0) (fun z => ((0:unitInterval):ℝ)*δ z) p = p
      exact layerMap_fixed p (Or.inr ⟨by simp [layerTarget],by simp⟩) }

theorem layerIsotopy_fixed (a b δ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hδ : Continuous δ)
    (hs : ∀ z, (0 < a z ∧ 0 < b z) ∨ (a z = b z ∧ δ z = 0))
    (t : unitInterval) (p : PullSpace)
    (h : (p 0 ≤ 0 ∧ 0 ≤ a (p 2)) ∨ (a (p 2) = b (p 2) ∧ δ (p 2) = 0)) :
    (layerIsotopy a b δ ha hb hδ hs).homeomorph t p = p := by
  change layerMap a (layerTarget a b t) (fun z => (t:ℝ)*δ z) p = p
  apply layerMap_fixed
  exact h.imp id (fun ⟨he,hd⟩ => ⟨(layerTarget_same t he).symm,by rw [hd,mul_zero]⟩)

/-- Two arcs that are graphs over height can be matched by an ambient
isotopy supported in their height layer and off the stationary half-plane. -/
theorem layerIsotopy_track (a b y₀ y₁ : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (h₀ : Continuous y₀) (h₁ : Continuous y₁)
    (hs : ∀ z, (0 < a z ∧ 0 < b z) ∨ (a z = b z ∧ y₁ z-y₀ z = 0)) :
    ∃ H : AmbientIsotopy PullSpace,
      (∀ z, H.homeomorph 1 (pullPoint (a z) (y₀ z) z) = pullPoint (b z) (y₁ z) z) ∧
      (∀ t p, p 0 ≤ 0 → 0 ≤ a (p 2) → H.homeomorph t p = p) ∧
      ∀ t p, a (p 2) = b (p 2) → y₀ (p 2) = y₁ (p 2) → H.homeomorph t p = p := by
  let δ := fun z => y₁ z-y₀ z
  let H := layerIsotopy a b δ ha hb (h₁.sub h₀) hs
  refine ⟨H,?_,fun t p h hp => layerIsotopy_fixed _ _ _ _ _ _ _ t p (Or.inl ⟨h,hp⟩),
    fun t p he hy => layerIsotopy_fixed _ _ _ _ _ _ _ t p (Or.inr ⟨he,sub_eq_zero.mpr hy.symm⟩)⟩
  intro z
  rcases hs z with ⟨hza,_⟩ | ⟨he,hd⟩
  · change layerMap a (layerTarget a b 1) (fun z => ((1:unitInterval):ℝ)*δ z)
      (pullPoint (a z) (y₀ z) z) = _
    have hr := layerRamp_of_le hza (le_rfl : a z ≤ a z)
    have hleft : layerTarget a b 1 z = b z := by simp [layerTarget]
    change pullPoint (layerAbscissa (a z) (layerTarget a b 1 z) (a z))
      (y₀ z+(((1:unitInterval):ℝ)*δ z)*layerRamp (a z) (a z)) z = _
    rw [layerAbscissa,hr,hleft]
    norm_num [δ]
  · have hf := layerIsotopy_fixed a b δ ha hb (h₁.sub h₀) hs 1
      (pullPoint (a z) (y₀ z) z) (Or.inr ⟨he,hd⟩)
    change H.homeomorph 1 _ = _ at hf
    rw [hf,he,sub_eq_zero.mp hd]

end
end KnotRemanence
