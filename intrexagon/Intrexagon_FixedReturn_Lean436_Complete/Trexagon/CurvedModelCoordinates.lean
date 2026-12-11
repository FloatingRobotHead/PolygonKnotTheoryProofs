import TrexagonCompat
import Trefoil.Statement

namespace Trefoil.OneHole.Extraction.CurvedModel
open Set

structure Chamber (A E L R F B : Space) where
  r : ℝ
  s : ℝ
  t : ℝ
  l : ℝ
  q : ℝ
  u : ℝ
  r_pos : 0 < r
  s_pos : 0 < s
  t_pos : 0 < t
  l_pos : 0 < l
  q_pos : 0 < q
  u_pos : 0 < u
  cross_order : s*l < r*q
  height_order : u < t
  esum : 0 < 1-r+s+t
  lsum : 0 < 1+l-q+u
  ecoord : (1-r+s+t) • E = (-r) • A+s • R+t • F+B
  lcoord : (1+l-q+u) • L = l • A+(-q) • R+u • F+B

theorem cross_order_of_clearance {A E L R F B : Space} {r s t d l q g : ℝ}
    (rp : 0<r) (lp : 0<l) (tp : 0<t) (dp : 0<d) (gp : 0<g)
    (es : -r+s+t+d=1) (ls : l-q+g=1)
    (e : E=(-r) • A+s • R+t • F+d • B)
    (el : L=l • A+(-q) • R+g • B)
    (clear : ∀ x∈Ioo (0:ℝ) 1, ∀ y z b : ℝ, 0≤y → 0≤z → 0≤b → y+z+b=1 →
      edge E L x ≠ y • R+z • F+b • B) : s*l < r*q := by
  by_contra! bad
  have pos := add_pos lp rp
  let x := r/(l+r)
  let j := l/(l+r)
  have xj : x+j=1 := by dsimp [x,j]; field_simp <;> ring
  have xp : 0<x := div_pos rp pos
  have jp : 0<j := div_pos lp pos
  have bal : x*l=j*r := by dsimp [x,j]; ring
  have nonneg : 0≤j*s-x*q := by
    change 0 ≤ l/(l+r)*s-r/(l+r)*q
    rw [show l/(l+r)*s-r/(l+r)*q=(s*l-r*q)/(l+r) by ring]
    exact div_nonneg (sub_nonneg.mpr bad) pos.le
  have total : (j*s-x*q)+j*t+(j*d+x*g)=1 := by
    linear_combination j*es+x*ls+xj-bal
  apply clear x ⟨xp,by linarith⟩ _ _ _ nonneg (mul_pos jp tp).le
    (add_pos (mul_pos jp dp) (mul_pos xp gp)).le total
  rw [edge,e,el,show 1-x=j by linarith]
  module

theorem chamber_certificate {A E L R F B : Space} {r s t d l q g h : ℝ}
    (rp : 0<r) (sp : 0<s) (tp : 0<t) (dp : 0<d) (lp : 0<l) (qp : 0<q)
    (gp : 0<g) (hp : 0<h) (order : s*l<r*q) (es : -r+s+t+d=1) (ls : l-q+g=1)
    (e : E=(-r) • A+s • R+t • F+d • B)
    (el : L=l • A+(-q) • R+g • B) :
    Nonempty (Chamber A E L R F (B+h • (B-F))) := by
  let k := (1+h)/d
  let m := (1+h)/g
  have kp : 0<k := div_pos (by linarith) dp
  have mp : 0<m := div_pos (by linarith) gp
  have kd : k*d=1+h := div_mul_cancel₀ _ dp.ne'
  have mg : m*g=1+h := div_mul_cancel₀ _ gp.ne'
  have a : 1-k*r+k*s+(k*t+h)=k := by linear_combination k*es-kd
  have b : 1+m*l-m*q+h=m := by linear_combination m*ls-mg
  refine ⟨⟨k*r,k*s,k*t+h,m*l,m*q,h,mul_pos kp rp,mul_pos kp sp,
    add_pos (mul_pos kp tp) hp,mul_pos mp lp,mul_pos mp qp,hp,?_,
    by linarith [mul_pos kp tp],a.symm ▸ kp,b.symm ▸ mp,?_,?_⟩⟩
  · calc
      (k*s)*(m*l) = (k*m)*(s*l) := by ring
      _ < (k*m)*(r*q) := mul_lt_mul_of_pos_left order (mul_pos kp mp)
      _ = (k*r)*(m*q) := by ring
  · rw [a,e]
    simp only [smul_add,smul_smul,kd]
    module
  · rw [b,el]
    simp only [smul_add,smul_smul,mg]
    module

end Trefoil.OneHole.Extraction.CurvedModel
