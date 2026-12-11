import TrexagonCompat
import Trefoil.Families

namespace Trefoil.Cone
open Set
noncomputable section

def perspective (s k l : ℝ) (v : Point) : Point :=
  let h := 1+s*v.1
  (k*v.1/h,v.2.1/h,l*v.2.2/h)

private def triple (a b c : Point) : ℝ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1*(b.1*c.2.2-b.2.2*c.1) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

private theorem expand_orient (a b c d : Point) :
    orient a b c d = triple b c d - triple a c d + triple a b d - triple a b c := by
  simp [orient,triple]; ring

private theorem triple_project (s k l : ℝ) (a b c : Point) :
    triple (perspective s k l a) (perspective s k l b) (perspective s k l c) =
      k*l*triple a b c/((1+s*a.1)*(1+s*b.1)*(1+s*c.1)) := by
  simp only [perspective,triple,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem four_fractions {A B C D : ℝ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hc : C ≠ 0) (hd : D ≠ 0) (m u v w z : ℝ) :
    m*u/(B*C*D) - m*v/(A*C*D) + m*w/(A*B*D) - m*z/(A*B*C) =
      m*(A*u-B*v+C*w-D*z)/(A*B*C*D) := by
  field_simp
  <;> ring

theorem orient_perspective {s k l : ℝ} {a b c d : Point}
    (ha : 1+s*a.1 ≠ 0) (hb : 1+s*b.1 ≠ 0) (hc : 1+s*c.1 ≠ 0)
    (hd : 1+s*d.1 ≠ 0) :
    orient (perspective s k l a) (perspective s k l b)
      (perspective s k l c) (perspective s k l d) =
      k*l*orient a b c d/((1+s*a.1)*(1+s*b.1)*(1+s*c.1)*(1+s*d.1)) := by
  rw [expand_orient,expand_orient a]
  simp only [triple_project]
  rw [four_fractions ha hb hc hd]
  congr 2
  simp only [triple]
  ring

theorem perspective_type {s k l : ℝ} {v : Fin 6 → Point} (g : GeneralPosition v)
    (hk : 0<k) (hl : 0<l) (slab : ∀ i, 0<1+s*(v i).1) :
    GeneralPosition (perspective s k l ∘ v) ∧
      SamePolygonType v (perspective s k l ∘ v) := by
  let K (t : Time) := 1-(t:ℝ)+t*k
  let L (t : Time) := 1-(t:ℝ)+t*l
  let path (t : Time) := perspective (t*s) (K t) (L t) ∘ v
  have pos (t : Time) (x : ℝ) (hx : 0<x) : 0 < 1-(t:ℝ)+t*x := by
    by_cases eq : (t:ℝ)=0
    · simp [eq]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
        (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm eq)) hx)
  have den (t : Time) (i) : 1+(t:ℝ)*s*(v i).1 ≠ 0 := by
    have h := pos t _ (slab i)
    exact ne_of_gt (by linarith only [h] : 0 < 1 + (t:ℝ)*s*(v i).1)
  have gp (t : Time) : GeneralPosition (path t) := by
    have one (a b c d : Fin 6) (v0 : orient (v a) (v b) (v c) (v d) ≠ 0) :
        orient (path t a) (path t b) (path t c) (path t d) ≠ 0 := by
      dsimp only [path,Function.comp_apply]
      rw [orient_perspective (den t a) (den t b) (den t c) (den t d)]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pos t _ hk).ne' (pos t _ hl).ne') v0)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (den t a) (den t b)) (den t c)) (den t d))
    exact ⟨one _ _ _ _ g.h0123, one _ _ _ _ g.h0124, one _ _ _ _ g.h0125,
      one _ _ _ _ g.h0134, one _ _ _ _ g.h0135, one _ _ _ _ g.h0145,
      one _ _ _ _ g.h0234, one _ _ _ _ g.h0235, one _ _ _ _ g.h0245,
      one _ _ _ _ g.h0345, one _ _ _ _ g.h1234, one _ _ _ _ g.h1235,
      one _ _ _ _ g.h1245, one _ _ _ _ g.h1345, one _ _ _ _ g.h2345⟩
  have cont : Continuous (fun t : Time => toSpace ∘ path t) := by
    apply continuous_pi; intro i
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro j
    fin_cases j <;> simp [toSpace,path,perspective,K,L,Function.comp_def] <;>
      fun_prop (disch := first | exact den _ _ | exact fun t => den t i)
  have start : path 0=v := by funext i; simp [path,perspective,K,L,Function.comp_def]
  have stop : path 1=perspective s k l ∘ v := by funext i; simp [path,K,L]
  exact ⟨stop ▸ gp 1, by
    have h := hexagon_family path gp cont 0 1
    rwa [start,stop] at h⟩

theorem perspective_rail {s k p x : ℝ} (hk : k ≠ 0)
    (hp : 1+s*p ≠ 0) (hx : 1+s*x ≠ 0) (different : p ≠ x) (Y : ℝ) :
    let g (w : ℝ) := k*w/(1+s*w)
    let Y' := Y/(1+s*x)
    perspective s k ((1+s*p)/k) (x,Y,Y^2/(p-x)) = (g x,Y',Y'^2/(g p-g x)) := by
  dsimp [perspective]
  congr 2
  have e : k*p/(1+s*p) - k*x/(1+s*x) = k*(p-x)/((1+s*p)*(1+s*x)) := by
    field_simp [hp, hx] <;> ring
    all_goals field_simp [show 1+p*s ≠ 0 by simpa [mul_comm] using! hp] <;> ring
  rw [e]
  field_simp [hp,hx,hk,sub_ne_zero.mpr different]
  <;> ring
  all_goals field_simp [hp,hx,hk,show 1+p*s ≠ 0 by simpa [mul_comm] using! hp] <;> ring

end
end Trefoil.Cone
