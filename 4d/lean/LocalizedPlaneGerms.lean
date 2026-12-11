import MarkedPlaneAlignment
import KnotRemanence.SmallAmbientMotion
namespace KnotRemanence.MarkedPlane
open Set Filter Metric Topology
open scoped NNReal
noncomputable section

theorem extend_displacement (s : Set ProjectionPlane) (d : ProjectionPlane → ProjectionPlane)
    {k : ℝ≥0} (hk : k < 1) (hl : LipschitzOnWith k d s) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ t x, x ∈ s →
      H.homeomorph t x = x + (t:ℝ) • d x := by
  have h₁ : LipschitzOnWith k (Prod.fst ∘ d) s := by
    simpa using LipschitzWith.prod_fst.comp_lipschitzOnWith hl
  have h₂ : LipschitzOnWith k (Prod.snd ∘ d) s := by
    simpa using LipschitzWith.prod_snd.comp_lipschitzOnWith hl
  obtain ⟨a,ha,ea⟩ := h₁.extend_real
  obtain ⟨b,hb,eb⟩ := h₂.extend_real
  let v (x : ProjectionPlane) := (a x,b x)
  have hv : LipschitzWith k v := by simpa [v] using ha.prodMk hb
  have h (t : unitInterval) : LipschitzWith k (fun x => (t:ℝ) • v x) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact ((mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)).trans
      (by simpa using (lipschitzWith_iff_norm_sub_le.mp hv x y)))
  refine ⟨smallDisplacementAmbientIsotopy hk (fun t x => (t:ℝ) • v x)
    (continuous_fst.subtype_val.smul (hv.continuous.comp continuous_snd)) h (by simp),?_⟩
  intro t x hx
  change x + (t:ℝ) • v x = _
  rw [show v x = d x from Prod.ext (ea hx).symm (eb hx).symm]

/-- A strictly differentiable plane chart fixing a point with derivative
within operator norm one of the identity extends, as a germ, to an ambient isotopy supported in any
prescribed neighborhood of the point. -/
theorem extend_small_germ (F : ProjectionPlane → ProjectionPlane) (p : ProjectionPlane)
    (fix : F p = p) {T : ProjectionPlane →L[ℝ] ProjectionPlane} (der : HasStrictFDerivAt F T p)
    (near : ‖T - ContinuousLinearMap.id ℝ ProjectionPlane‖ < 1)
    {u : Set ProjectionPlane} (hu : u ∈ 𝓝 p) :
    ∃ H : AmbientIsotopy ProjectionPlane, (∀ᶠ x in 𝓝 p, H.homeomorph 1 x = F x) ∧
      ∀ t x, x ∉ u → H.homeomorph t x = x := by
  classical
  let v := F - id
  have hder := der.sub (hasStrictFDerivAt_id (𝕜 := ℝ) p)
  obtain ⟨k,hk,smallK⟩ := exists_between (show ‖T - ContinuousLinearMap.id ℝ ProjectionPlane‖₊ < 1 from near)
  obtain ⟨s,hs,lip⟩ := hder.exists_lipschitzOnWith_of_nnNorm_lt k hk
  change LipschitzOnWith k v s at lip
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hu)
  let D := ball p (r/2)
  let E := (ball p r)ᶜ
  let d := fun x => if x ∈ D then v x else 0
  have small {x : ProjectionPlane} (hx : x ∈ D) : x ∈ s := (inside (by
    change dist x p < r/2 at hx; exact lt_trans hx (by linarith : r/2 < r))).1
  have d0 : p ∈ D := Metric.mem_ball_self (by positivity)
  have mixed {x y : ProjectionPlane} (hx : x ∈ D) (hy : y ∈ E) :
      dist (v x) 0 ≤ (k:ℝ) * dist x y := by
    have he : v p = 0 := sub_eq_zero.mpr fix
    have h := lip.dist_le_mul x (small hx) p (small d0)
    rw [he] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ k.coe_nonneg)
    change dist x p < r/2 at hx
    change ¬dist y p < r at hy
    linarith [dist_triangle y x p,dist_comm x y]
  have ex {y : ProjectionPlane} (hy : y ∈ E) : y ∉ D := by
    change ¬dist y p < r at hy
    change ¬dist y p < r/2
    linarith
  have ld : LipschitzOnWith k d (D ∪ E) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases hx with h | h <;> rcases hy with g | g
    · simpa [d,h,g] using lip.dist_le_mul x (small h) y (small g)
    · simpa [d,h,ex g] using mixed h g
    · simpa [d,ex h,g,dist_comm (v y) 0,dist_comm y x] using mixed g h
    · simp [d,ex h,ex g,mul_nonneg k.coe_nonneg dist_nonneg]
  obtain ⟨H,act⟩ := extend_displacement _ d smallK ld
  refine ⟨H,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds p (by positivity : 0 < r/2)] with x hx
    have hd : x ∈ D := hx
    rw [act 1 x (Or.inl hd)]; simp [d,hd,v]
  · intro t x hx
    have h : x ∈ E := fun mem => hx (inside mem).2
    rw [act t x (Or.inr h)]; simp [d,ex h]

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.extend_small_germ
