module

public import KnotRemanence.PolygonGaussEvent

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

theorem height_det_of_branch_eq (A B C D N : Point3) (s t h : ℝ)
    (he : edgePoint A B s = edgePoint C D t + h • N) :
    h * AxialCross.determinant N A B C D = scalarTriple (B-A) (C-A) (D-A) := by
  unfold edgePoint at he
  have hw : C-A = s • (B-A)-t • (D-C)-h • N := by
    linear_combination (norm := abel) -he
  rw [← neg_neg (scalarTriple (B-A) (C-A) (D-A)),← crossing_height_volume,hw]
  simp only [AxialCross.determinant,scalarTriple,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem decide_positive_ne_of_mul_neg {s t : ℝ} (h : s*t < 0) :
    decide (0 < s) ≠ decide (0 < t) := by
  rcases mul_neg_iff.mp h with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · simp [hs,not_lt_of_gt ht]
  · simp [ht,not_lt_of_gt hs]

/-- Changing the axial projection at a transverse wall still yields a
genuine crossing change. The signs of both height and writhe reverse. -/
theorem PolygonCrossingEvent.axial_signs_reverse {I : Type*} [Fintype I]
    (P : CyclicPolygon I Point3) (p : ℝ → I → Point3) (τ : ℝ)
    (hp : ∀ i, Continuous (fun t => p t i)) (e : PolygonCrossingEvent P p τ)
    (N : Point3) (hN : AxialCross.determinant N (p τ e.left) (p τ (P.next e.left))
      (p τ e.right) (p τ (P.next e.right)) ≠ 0) :
    let A := fun t => p t e.left
    let B := fun t => p t (P.next e.left)
    let C := fun t => p t e.right
    let D := fun t => p t (P.next e.right)
    let H := fun t => AxialCross.height N (A t) (B t) (C t) (D t)
    let δ := fun t => AxialCross.determinant N (A t) (B t) (C t) (D t)
    ∃ U ∈ 𝓝 τ, ∀ t ∈ U, ∀ w ∈ U, w < τ → τ < t →
      decide (0 < H t) ≠ decide (0 < H w) ∧
      decide (0 < H t*δ t) ≠ decide (0 < H w*δ w) := by
  let A := fun t => p t e.left
  let B := fun t => p t (P.next e.left)
  let C := fun t => p t e.right
  let D := fun t => p t (P.next e.right)
  let H := fun t => AxialCross.height N (A t) (B t) (C t) (D t)
  let δ := fun t => AxialCross.determinant N (A t) (B t) (C t) (D t)
  let δ₀ := fun t => AxialCross.determinant e.normal (A t) (B t) (C t) (D t)
  let volume := fun t => scalarTriple (B t-A t) (C t-A t) (D t-A t)
  change ∃ U ∈ 𝓝 τ, ∀ t ∈ U, ∀ w ∈ U, w < τ → τ < t →
      decide (0 < H t) ≠ decide (0 < H w) ∧
      decide (0 < H t*δ t) ≠ decide (0 < H w*δ w)
  have hδ : Continuous δ := AxialCross.continuous_determinant N (hp _) (hp _) (hp _) (hp _)
  have hδ₀ : Continuous δ₀ := AxialCross.continuous_determinant e.normal (hp _) (hp _) (hp _) (hp _)
  have hpos : 0 < δ₀ τ := by
    change 0 < scalarTriple (B τ-A τ) (D τ-C τ) e.normal
    rw [e.normal_eq_cross]
    exact triple_crossProduct_pos _ _ e.transverseDirections
  have hx : ∀ᶠ t in 𝓝 τ, 0 < δ₀ t ∧ δ t ≠ 0 ∧
      decide (0 < δ t) = decide (0 < δ τ) ∧ e.height t*δ₀ t = volume t ∧
      (τ < t → 0 < e.slope*e.height t) ∧ (t < τ → e.slope*e.height t < 0) := by
    have h₀ : ∀ᶠ t in 𝓝 τ, 0 < δ₀ t := hδ₀.continuousAt (Ioi_mem_nhds hpos)
    filter_upwards [h₀,hδ.continuousAt.eventually_ne hN,
      eventually_positive_bit hδ.continuousAt hN,e.localModel,e.changesSign] with t h₀ hn hs he hsgn
    exact ⟨h₀,hn,hs,height_det_of_branch_eq _ _ _ _ _ _ _ _ he.2.2,hsgn.1,hsgn.2.1⟩
  refine ⟨_,hx,?_⟩
  intro t ht w hw hwτ hτt
  have ht₀ := ht.1
  have hw₀ := hw.1
  have hdpos : 0 < δ t*δ w := by
    have heq := ht.2.2.1.trans hw.2.2.1.symm
    rw [decide_eq_decide] at heq
    rcases lt_or_gt_of_ne ht.2.1 with h | h
    · have h' : δ w < 0 := lt_of_le_of_ne (not_lt.mp (fun h₁ => (not_lt_of_gt h) (heq.mpr h₁))) hw.2.1
      exact mul_pos_of_neg_of_neg h h'
    · exact mul_pos h (heq.mp h)
  have hv : e.height t * e.height w < 0 := by
    have hm := mul_neg_of_pos_of_neg (ht.2.2.2.2.1 hτt) (hw.2.2.2.2.2 hwτ)
    have heq : e.slope * e.height t * (e.slope * e.height w) =
        e.slope^2 * (e.height t*e.height w) := by ring
    rw [heq] at hm
    exact neg_of_mul_neg_right hm (sq_nonneg _)
  have hvol : volume t*volume w < 0 := by
    rw [← ht.2.2.2.1,← hw.2.2.2.1,show e.height t*δ₀ t*(e.height w*δ₀ w) =
      (e.height t*e.height w)*(δ₀ t*δ₀ w) by ring]
    exact mul_neg_of_neg_of_pos hv (mul_pos ht₀ hw₀)
  have eq_t : H t*δ t = volume t := AxialCross.height_mul_det _ _ _ _ _ ht.2.1
  have eq_w : H w*δ w = volume w := AxialCross.height_mul_det _ _ _ _ _ hw.2.1
  have hheight : H t*H w < 0 := by
    rw [← eq_t,← eq_w,show H t*δ t*(H w*δ w) = (H t*H w)*(δ t*δ w) by ring] at hvol
    exact neg_of_mul_neg_left hvol hdpos.le
  exact ⟨decide_positive_ne_of_mul_neg hheight,decide_positive_ne_of_mul_neg (by rwa [eq_t,eq_w])⟩

end
end KnotRemanence
