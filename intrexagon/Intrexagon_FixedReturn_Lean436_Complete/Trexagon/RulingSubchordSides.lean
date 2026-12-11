import TrexagonCompat
import RulingPhysicalSides

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem projected_subchord (x y z : ℝ → ℝ) {j i o b q lj li : ℝ}
    (hq : q∈Ioo 0 1) (gap : b-o≠0) (jn : lj≠0) (in' : li≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=o+q*(b-o)) (yj : y j=0) (zj : z j=0)
    (xi : x i=b) (yi : y i=0) (zi : z i=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=lj*(o+q*(b-o)))
    (dyi : deriv y i=li) (dzi : deriv z i=li*b) :
    ∃ u f : ℝ → ℝ, u i=j ∧ f i=q ∧ DifferentiableAt ℝ u i ∧
      ∀ᶠ s in 𝓝[≠] i, f s∈Ioo 0 1 ∧ o+f s*(x s-o)=x (u s) ∧ f s*y s=y (u s) ∧
        0<(s-i)*((b-o)*li)*(f s*z s-z (u s)) := by
  let X (s : ℝ) := (x s-o)/(b-o)
  let Z (s : ℝ) := (z s-o*y s)/(b-o)
  have cX : ContDiff ℝ 1 X := (cx.sub contDiff_const).div_const _
  have cZ : ContDiff ℝ 1 Z := (cz.sub (contDiff_const.mul cy)).div_const _
  have dZ (s : ℝ) : deriv Z s=(deriv z s-o*deriv y s)/(b-o) :=
    ((((cz.differentiable (by norm_num)).differentiableAt (x:=s)).hasDerivAt.sub
      ((cy.differentiable (by norm_num)).differentiableAt.hasDerivAt.const_mul o)).div_const _).deriv
  have dZj : deriv Z j=lj*q := by rw [dZ,dzj,dyj]; field_simp [gap] <;> ring
  have dZi : deriv Z i=li := by rw [dZ,dzi,dyi]; field_simp [gap] <;> ring
  obtain ⟨u,f,u0,f0,du,proj,_unique,der⟩ := projected_shortcut_crossing X y Z hq jn cX cy cZ
    (by simp [X,xj,gap]) yj (by simp [Z,zj,yj])
    (by simp [X,xi,gap]) yi (by simp [Z,zi,yi]) dyj dZj dyi dZi
  let H (s : ℝ) := f s*(Z s-q*y s)-(Z (u s)-q*y (u s))
  have h0 : H i=0 := by simp [H,u0,Z,yj,yi,zi,zj]
  have sign := physical_side_sign hq in' h0 der
  refine ⟨u,f,u0,f0,du,?_⟩
  filter_upwards [proj.filter_mono nhdsWithin_le_nhds,sign] with s hs positive
  have ex := hs.2.1
  dsimp [X] at ex
  field_simp [gap] at ex
  refine ⟨hs.1,by linarith only [ex],hs.2.2,?_⟩
  have hgap : (b-o)*H s=f s*z s-z (u s) := by
    dsimp [H,Z]; field_simp [gap]
    linear_combination -(o+(b-o)*q)*hs.2.2
  rw [←hgap]
  have eq : (s-i)*((b-o)*li)*((b-o)*H s)=(b-o)^2*((s-i)*(li*H s)) := by ring
  rw [eq]; exact mul_pos (sq_pos_of_ne_zero gap) positive

end
end Trefoil.Nondevelopable
