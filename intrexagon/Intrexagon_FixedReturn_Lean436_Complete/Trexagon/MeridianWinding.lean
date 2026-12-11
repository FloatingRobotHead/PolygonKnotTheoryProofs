import TrexagonCompat
import PiercingMeridian
import Trefoil.TangleWinding
import Mathlib.Topology.Path

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section

noncomputable def UnitMeridianWinding (loop rim : Set Space) : Prop :=
  ∃ (x : Space) (p : Path x x) (F : C(Space,ℂ)) (L : C(Time,ℂ)),
    range p = loop ∧ F ⁻¹' {0} = rim ∧ (∀ t, F (p t) ≠ 0) ∧ L 0=0 ∧
    (∀ t, Complex.exp (L t) * F x = F (p t)) ∧
    (L 1 = 2 * (Real.pi : ℂ) * Complex.I ∨ L 1 = -(2 * (Real.pi : ℂ) * Complex.I))

private theorem log_difference_pos {z : ℂ} (h : 0<z.im) :
    Complex.log (-z) - Complex.log z = -(Real.pi * Complex.I) := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

private theorem log_difference_neg {z : ℂ} (h : z.im<0) :
    Complex.log (-z) - Complex.log z = Real.pi * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

theorem winding_of_two_slits {X Y : Space} (p : Path X Y) (q : Path Y X)
    (F : C(Space,ℂ)) (rim : Set Space) (zero : F ⁻¹' {0}=rim)
    (first : ∀ t, F (p t)∈Complex.slitPlane)
    (second : ∀ t, -F (q t)∈Complex.slitPlane)
    (opposite : (F X).im*(F Y).im<0) :
    UnitMeridianWinding (range p ∪ range q) rim := by
  let a (t : Time) := Complex.log (F (p t))-Complex.log (F X)
  let b (t : Time) := Complex.log (-(F (q t)))-Complex.log (-(F Y))+a 1
  have ca : Continuous a := ((F.continuous.comp p.continuous).clog first).sub continuous_const
  have cb : Continuous b := (((F.continuous.comp q.continuous).neg.clog second).sub continuous_const).add continuous_const
  have start : a 0=0 := by simp [a]
  have join : b 0=a 1 := by simp [b]
  let A : Path 0 (a 1) := ⟨⟨a,ca⟩,start,rfl⟩
  let B : Path (a 1) (b 1) := ⟨⟨b,cb⟩,join,rfl⟩
  let L := A.trans B
  have px : F X≠0 := by simpa using! Complex.slitPlane_ne_zero (first 0)
  have py : F Y≠0 := by simpa using! Complex.slitPlane_ne_zero (first 1)
  have lawA (t : Time) : Complex.exp (A t)*F X=F (p t) := by
    change Complex.exp (Complex.log _-Complex.log _)*_=_
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (first t)),Complex.exp_log px]
    exact div_mul_cancel₀ _ px
  have lawB (t : Time) : Complex.exp (B t)*F X=F (q t) := by
    change Complex.exp (_+a 1)*_=_
    rw [Complex.exp_add,mul_assoc,show Complex.exp (a 1)*F X=F Y by simpa using! lawA 1,
      Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (second t)),
      Complex.exp_log (neg_ne_zero.mpr py),neg_div_neg_eq,div_mul_cancel₀ _ py]
  refine ⟨X,p.trans q,F,L.toContinuousMap,Path.trans_range p q,zero,?_,L.source,?_,?_⟩
  · intro t; rw [Path.trans_apply]; split
    · exact Complex.slitPlane_ne_zero (first _)
    · exact neg_ne_zero.mp (Complex.slitPlane_ne_zero (second _))
  · intro t; change Complex.exp ((A.trans B) t)*F X=F ((p.trans q) t)
    by_cases hh : (t:ℝ)≤1/2
    · simp only [Path.trans_apply,dif_pos hh]; exact lawA _
    · simp only [Path.trans_apply,dif_neg hh]; exact lawB _
  · change L 1=_ ∨ L 1=_
    rw [L.target]
    have e : b 1=(Complex.log (-(F X))-Complex.log (F X))-
        (Complex.log (-(F Y))-Complex.log (F Y)) := by simp [b,a]; ring
    rw [e]
    rcases mul_neg_iff.mp opposite with ⟨xp,yn⟩|⟨xn,yp⟩
    · right; rw [log_difference_pos xp,log_difference_neg yn]; ring
    · left; rw [log_difference_neg xn,log_difference_pos yp]; ring

end
end Trefoil.OneHole.Extraction
