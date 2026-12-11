import TrexagonCompat
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Trefoil.RankThreeReversal
open Set

structure FourTests (Y Z : ℝ → ℝ) (A C B b c : ℝ) : Prop where
  negativeEarly : ∀ s ∈ Ioo A C, Y s < 0 → ¬ (b < Z s / Y s ∧ Z s / Y s < c)
  positiveEarly : ∀ s ∈ Ioo A C, 0 < Y s → ¬ (b < Z s / Y s ∧ Z s / Y s < c)
  lowMiddle : ∀ s ∈ Ioo C B, 0 < Y s → ¬ Z s / Y s < b
  bothEarly : ∀ s ∈ Ioo A C, ¬ (0 < Z s-b*Y s ∧ 0 < Z s-c*Y s)

def revY (Y : ℝ → ℝ) (s : ℝ) := Y (-s)
def revZ (Y Z : ℝ → ℝ) (s : ℝ) := Y (-s)-Z (-s)

@[simp] theorem revY_neg (Y : ℝ → ℝ) (s : ℝ) : revY Y (-s) = Y s := by simp [revY]
@[simp] theorem revZ_neg (Y Z : ℝ → ℝ) (s : ℝ) :
    revZ Y Z (-s) = Y s-Z s := by simp [revZ]

theorem reversed_form (Y Z : ℝ → ℝ) (i s : ℝ) :
    revZ Y Z (-s) - (1-i) * revY Y (-s) = -(Z s-i*Y s) := by
  simp only [revY_neg, revZ_neg]
  ring

theorem reversed_tangent {Y Z : ℝ → ℝ} {u x v : ℝ}
    (hY : HasDerivAt Y v u) (hZ : HasDerivAt Z (x*v) u) :
    HasDerivAt (revY Y) (-v) (-u) ∧
    HasDerivAt (revZ Y Z) ((1-x)*(-v)) (-u) := by
  have neg : HasDerivAt (fun s : ℝ => -s) (-1) (-u) := hasDerivAt_neg _
  have dy : HasDerivAt (revY Y) (-v) (-u) := by
    simpa [revY, Function.comp_def] using!
      (show HasDerivAt Y v (-(-u)) by simpa using! hY).comp (-u) neg
  have dz : HasDerivAt (revY Z) (-(x*v)) (-u) := by
    simpa [revY, Function.comp_def] using!
      (show HasDerivAt Z (x*v) (-(-u)) by simpa using! hZ).comp (-u) neg
  exact ⟨dy, (show (1-x)*(-v) = -v - -(x*v) by ring) ▸ dy.sub dz⟩

theorem normalize_mixed_speeds {vC vB vD : ℝ} (hc : vC ≠ 0) (hb : vB ≠ 0)
    (hd : vD ≠ 0) (mixed : decide (vC*vD < 0) ≠ decide (vB*vD < 0)) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧ 0 < sign*vC ∧ sign*vB < 0 := by
  have different : ¬ ((vC*vD < 0) ↔ (vB*vD < 0)) := by
    intro h
    apply mixed
    simp only [h]
  rcases lt_or_gt_of_ne hc with hc|hc <;> rcases lt_or_gt_of_ne hb with hb|hb
  · exfalso
    rcases lt_or_gt_of_ne hd with hd|hd
    · exact different (iff_of_false (not_lt_of_ge (mul_pos_of_neg_of_neg hc hd).le)
        (not_lt_of_ge (mul_pos_of_neg_of_neg hb hd).le))
    · exact different (iff_of_true (mul_neg_of_neg_of_pos hc hd) (mul_neg_of_neg_of_pos hb hd))
  · exact ⟨-1, Or.inr rfl, by simpa using! hc, by simpa using! hb⟩
  · exact ⟨1, Or.inl rfl, by simpa using! hc, by simpa using! hb⟩
  · exfalso
    rcases lt_or_gt_of_ne hd with hd|hd
    · exact different (iff_of_true (mul_neg_of_pos_of_neg hc hd) (mul_neg_of_pos_of_neg hb hd))
    · exact different (iff_of_false (not_lt_of_ge (mul_pos hc hd).le)
        (not_lt_of_ge (mul_pos hb hd).le))

structure SamplingMarks (X Y Z : ℝ → ℝ) (A C B D b c : ℝ) : Prop where
  aC : A < C
  cB : C < B
  bD : B < D
  span : D < A + 1
  zero_b : 0 < b
  b_c : b < c
  c_one : c < 1
  atA : X A = 0 ∧ Y A = 0 ∧ Z A = 0
  atC : X C = c ∧ Y C = 0 ∧ Z C = 0
  atB : X B = b ∧ Y B = 0 ∧ Z B = 0
  atD : X D = 1 ∧ Y D = 0 ∧ Z D = 0
  tanA : ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt Y v A ∧ HasDerivAt Z (0*v) A
  tanC : ∃ v : ℝ, 0 < v ∧ HasDerivAt Y v C ∧ HasDerivAt Z (c*v) C
  tanB : ∃ v : ℝ, v < 0 ∧ HasDerivAt Y v B ∧ HasDerivAt Z (b*v) B
  tanD : ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt Y v D ∧ HasDerivAt Z (1*v) D

theorem SamplingMarks.reversed {X Y Z : ℝ → ℝ} {A C B D b c : ℝ}
    (m : SamplingMarks X Y Z A C B D b c) :
    SamplingMarks (fun u => 1-X (-u)) (revY Y) (revZ Y Z)
      (-D) (-B) (-C) (-A) (1-c) (1-b) := by
  refine ⟨neg_lt_neg m.bD,neg_lt_neg m.cB,neg_lt_neg m.aC,by linarith [m.span],
    by linarith [m.c_one],by linarith [m.b_c],by linarith [m.zero_b],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [m.atD.1,m.atD.2.1,m.atD.2.2]
  · simp [m.atB.1,m.atB.2.1,m.atB.2.2]
  · simp [m.atC.1,m.atC.2.1,m.atC.2.2]
  · simp [m.atA.1,m.atA.2.1,m.atA.2.2]
  · obtain ⟨v,nz,dy,dz⟩ := m.tanD
    obtain ⟨dy',dz'⟩ := reversed_tangent dy dz
    exact ⟨-v,neg_ne_zero.mpr nz,dy',by simpa using! dz'⟩
  · obtain ⟨v,vn,dy,dz⟩ := m.tanB
    obtain ⟨dy',dz'⟩ := reversed_tangent dy dz
    exact ⟨-v,neg_pos.mpr vn,dy',dz'⟩
  · obtain ⟨v,vp,dy,dz⟩ := m.tanC
    obtain ⟨dy',dz'⟩ := reversed_tangent dy dz
    exact ⟨-v,neg_neg_of_pos vp,dy',dz'⟩
  · obtain ⟨v,nz,dy,dz⟩ := m.tanA
    obtain ⟨dy',dz'⟩ := reversed_tangent dy dz
    exact ⟨-v,neg_ne_zero.mpr nz,dy',by simpa using! dz'⟩

private theorem FourTests.early_slope {Y Z : ℝ → ℝ} {A C B b c s : ℝ}
    (h : FourTests Y Z A C B b c) (hs : s ∈ Ioo A C) (nonzero : Y s ≠ 0) :
    ¬ (b < Z s / Y s ∧ Z s / Y s < c) := by
  rcases lt_or_gt_of_ne nonzero with hn|hp
  · exact h.negativeEarly s hs hn
  · exact h.positiveEarly s hs hp

theorem exclusions_on_original_arcs {Y Z : ℝ → ℝ} {A C B D b c : ℝ}
    (direct : FourTests Y Z A C B b c)
    (rev : FourTests (revY Y) (revZ Y Z) (-D) (-B) (-C) (1-c) (1-b)) :
    (∀ s, s ∈ Ioo A C ∨ s ∈ Ioo B D → Y s ≠ 0 → ¬(b < Z s/Y s ∧ Z s/Y s < c)) ∧
    (∀ s ∈ Ioo A C, ¬(0 < Z s-b*Y s ∧ 0 < Z s-c*Y s)) ∧
    (∀ s ∈ Ioo B D, ¬(Z s-b*Y s < 0 ∧ Z s-c*Y s < 0)) ∧
    (∀ s ∈ Ioo C B, 0 < Y s → b ≤ Z s/Y s ∧ Z s/Y s ≤ c) := by
  have ratio (s) (hy : Y s ≠ 0) : revZ Y Z (-s) / revY Y (-s) = 1 - Z s/Y s := by
    simp [sub_div,hy]
  refine ⟨?_,direct.bothEarly,?_,?_⟩
  · intro s hs hn
    rcases hs with early|late
    · exact direct.early_slope early hn
    have hrev : -s ∈ Ioo (-D) (-B) := ⟨neg_lt_neg late.2,neg_lt_neg late.1⟩
    have no := rev.early_slope hrev (by simpa using! hn)
    rw [ratio s hn] at no
    rintro ⟨lo,hi⟩
    exact no ⟨by linarith,by linarith⟩
  · intro s hs
    have hrev : -s ∈ Ioo (-D) (-B) := ⟨neg_lt_neg hs.2,neg_lt_neg hs.1⟩
    have hp := rev.bothEarly (-s) hrev
    rw [reversed_form, reversed_form] at hp
    rintro ⟨h,h'⟩
    exact hp ⟨neg_pos.mpr h',neg_pos.mpr h⟩
  · intro s hs yp
    have hrev : -s ∈ Ioo (-B) (-C) := ⟨neg_lt_neg hs.2,neg_lt_neg hs.1⟩
    have hi := le_of_not_gt (rev.lowMiddle (-s) hrev (by simpa using! yp))
    rw [ratio s yp.ne'] at hi
    exact ⟨le_of_not_gt (direct.lowMiddle s hs yp), by linarith⟩

end Trefoil.RankThreeReversal
