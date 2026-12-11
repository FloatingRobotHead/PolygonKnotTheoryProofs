import TrexagonCompat
import SplitBandTwist

namespace Trefoil.SplitBand
open Set Planar Metric Topology
noncomputable section

def ribbon (a b c : ℝ) (hand : Bool) (p : Time × Icc (-c) c) : Space :=
  rail a b p.2.val p.1.val hand

private theorem width_sq {c : ℝ} (u : Icc (-c) c) : u.val ^ 2 ≤ c ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (show 0 ≤ c + u.val by linarith [u.property.1])]

private theorem ribbon_level {a b c : ℝ} (ab : a < b) (fit : c^2 ≤ a)
    (hand : Bool) (p : Time × Icc (-c) c) :
    radialLevel (ribbon a b c hand p) = a + (b-a)*p.1.val :=
  rail_level _ _ _ _ ((width_sq p.2).trans (fit.trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab.le) p.1.property.1)))) hand

theorem ribbon_embedding {a b c : ℝ} (ab : a < b) (fit : c^2 ≤ a) (hand : Bool) :
    IsEmbedding (ribbon a b c hand) := by
  have cont : Continuous (ribbon a b c hand) := by
    unfold ribbon rail
    apply continuous_pack
    · fun_prop
    · cases hand <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  apply (cont.isClosedEmbedding ?_).isEmbedding
  intro p q eq
  have lev := congrArg radialLevel eq
  rw [ribbon_level ab fit, ribbon_level ab fit] at lev
  have t : p.1.val = q.1.val := mul_left_cancel₀ (sub_ne_zero.mpr ab.ne') (add_left_cancel lev)
  have w := congrArg side eq
  simp only [ribbon,rail,side_pack,t] at w
  exact Prod.ext (Subtype.ext t) (Subtype.ext (Complex.ofReal_injective
    (mul_right_cancel₀ (Complex.exp_ne_zero _) w)))

theorem sphere_inter_ribbon {a b c : ℝ} (ab : a < b) (fit : c^2 ≤ a)
    (hand : Bool) (s : Time) :
    sphere (0 : Space) (Real.sqrt (a+(b-a)*s.val)) ∩ range (ribbon a b c hand) =
      range (fun u : Icc (-c) c => ribbon a b c hand (s,u)) := by
  have pos : 0 ≤ a+(b-a)*s.val := (sq_nonneg c).trans
    (fit.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab.le) s.property.1)))
  have sum_sq (x : Space) : ∑ j, (x j)^2 = radialLevel x := by
    simp only [Fin.sum_univ_three,radialLevel,Complex.sq_norm,Complex.normSq_apply,side_re,side_im]
    ring
  have on (p : Time × Icc (-c) c) : ribbon a b c hand p ∈
      sphere (0 : Space) (Real.sqrt (a+(b-a)*s.val)) ↔ p.1 = s := by
    rw [EuclideanSpace.sphere_zero_eq _ (Real.sqrt_nonneg _)]
    change (∑ j, (ribbon a b c hand p j)^2) = _ ↔ _
    rw [sum_sq,ribbon_level ab fit,Real.sq_sqrt pos]
    constructor
    · intro eq
      exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr ab.ne') (add_left_cancel eq))
    · rintro eq; rw [eq]
  ext x
  constructor
  · rintro ⟨hs,p,rfl⟩
    exact ⟨p.2,by rw [← (on p).mp hs]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(on (s,u)).mpr rfl,mem_range_self (s,u)⟩

theorem twist_carries_whole_ribbon {a b c : ℝ} (ab : a < b) (fit : c^2 ≤ a) :
    (∀ p, twist a b 1 (ribbon a b c false p) = ribbon a b c true p) ∧
    (∀ p : Time × Icc (-c) c, p.1 = 0 ∨ p.1 = 1 →
      twist a b 1 (ribbon a b c false p) = ribbon a b c false p) := by
  refine ⟨fun p => twist_swaps_rails a b _ _ ab ((width_sq p.2).trans fit) p.1.property,?_⟩
  intro p side
  rcases side with h | h
  · apply twist_full_near _ _ ab
    simp [ribbon_level ab fit,h]
  · apply twist_far _ _ _ ab
    simp [ribbon_level ab fit,h]

end
end Trefoil.SplitBand
