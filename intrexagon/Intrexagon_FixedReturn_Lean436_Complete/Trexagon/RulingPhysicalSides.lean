import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem projected_shortcut_crossing_with_fraction_derivative (x y z : ℝ → ℝ) {i t p li ld : ℝ}
    (hp : p ∈ Ioo 0 1) (nz : li≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0)
    (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyi : deriv y i=li) (dzi : deriv z i=li*p)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ (u fraction : ℝ → ℝ), u t=i ∧ fraction t=p ∧ DifferentiableAt ℝ u t ∧
      DifferentiableAt ℝ fraction t ∧
      (∀ᶠ s in 𝓝 t, fraction s ∈ Ioo 0 1 ∧
        fraction s*x s=x (u s) ∧ fraction s*y s=y (u s)) ∧
      (∀ᶠ v in 𝓝 i, ∀ s, y v/x v=y s/x s → v=u s) ∧
      HasDerivAt (fun s => fraction s*(z s-p*y s)-(z (u s)-p*y (u s)))
        (p*ld*(1-p)) t := by
  let g (s : ℝ) := y s/x s
  have xi' : x i≠0 := xi.trans_ne hp.1.ne'
  have xt' : x t≠0 := xt.trans_ne one_ne_zero
  have gi : g i=0 := by simp [g,yi]
  have gt : g t=0 := by simp [g,yt]
  have reg {s : ℝ} (xn : x s≠0) : ContDiffAt ℝ 1 g s :=
    cy.contDiffAt.div cx.contDiffAt xn
  have di' := ((cy.differentiable (by norm_num)).differentiableAt (x:=i)).hasDerivAt.div
    ((cx.differentiable (by norm_num)).differentiableAt.hasDerivAt) xi'
  have di : HasDerivAt g (li/p) i := by
    convert! di' using 1
    rw [dyi,xi,yi]; field_simp [hp.1.ne'] <;> ring
  have strict := (reg xi').hasStrictDerivAt' di (by norm_num)
  have un : li/p ≠ 0 := div_ne_zero nz hp.1.ne'
  let inv := strict.localInverse g (li/p) i un
  let u (s : ℝ) := inv (g s)
  have ist := strict.hasStrictFDerivAt_equiv un
  have u0 : u t=i := by change inv (g t)=i; rw [gt,←gi]; exact ist.localInverse_apply_image
  have dginv : DifferentiableAt ℝ inv (g t) := by rw [gt,←gi]; exact (strict.to_localInverse un).hasDerivAt.differentiableAt
  have dg := (reg xt').differentiableAt (by norm_num)
  have du : DifferentiableAt ℝ u t := dginv.comp t dg
  have localEq : ∀ᶠ s in 𝓝 t, g (u s)=g s := by
    have ri : ∀ᶠ w in 𝓝 (g t), g (inv w)=w := by rw [gt,←gi]; exact ist.eventually_right_inverse
    exact dg.continuousAt.eventually ri
  let f (s : ℝ) := x (u s)/x s
  have fp : f t=p := by simp [f,u0,xt,xi]
  have diffX := cx.differentiable (by norm_num)
  have diffY := cy.differentiable (by norm_num)
  have diffZ := cz.differentiable (by norm_num)
  have df : DifferentiableAt ℝ f t := (diffX.differentiableAt.comp t du).div diffX.differentiableAt xt'
  refine ⟨u,f,u0,fp,du,df,?_,?_,?_⟩
  · have xb := (diffX.differentiableAt (x:=t)).continuousAt.eventually_ne xt'
    have atI : x (u t) ≠ 0 := u0 ▸ xi'
    have xu := (diffX.differentiableAt.comp t du).continuousAt.eventually_ne atI
    filter_upwards [df.continuousAt.eventually (isOpen_Ioo.mem_nhds (fp.symm ▸ hp)),xb,xu,localEq] with s mem sn un' eq
    refine ⟨mem,div_mul_cancel₀ _ sn,?_⟩
    dsimp [g] at eq
    change x (u s) ≠ 0 at un'
    dsimp [f]
    field_simp [sn,un'] at eq ⊢
    linarith only [eq]
  · filter_upwards [ist.eventually_left_inverse] with v hv
    intro s eq
    change g v=g s at eq
    change inv (g v)=v at hv
    rw [←hv,eq]
  · let H (s : ℝ) := z s-p*y s
    have h (s : ℝ) : HasDerivAt H (deriv z s-p*deriv y s) s :=
      diffZ.differentiableAt.hasDerivAt.sub (diffY.differentiableAt.hasDerivAt.const_mul p)
    have hi : HasDerivAt H 0 (u t) := by rw [u0]; convert! h i using 1; rw [dzi,dyi]; ring
    have hu : HasDerivAt (H ∘ u) 0 t := by simpa using! hi.comp t du.hasDerivAt
    have result := (df.hasDerivAt.mul (h t)).sub hu
    change HasDerivAt (fun s => f s*H s-H (u s)) _ _
    convert! result using 1
    simp [H,zt,yt,fp,dyt,dzt]; ring

theorem projected_shortcut_crossing (x y z : ℝ → ℝ) {i t p li ld : ℝ}
    (hp : p ∈ Ioo 0 1) (nz : li≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0)
    (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyi : deriv y i=li) (dzi : deriv z i=li*p)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ (u fraction : ℝ → ℝ), u t=i ∧ fraction t=p ∧ DifferentiableAt ℝ u t ∧
      (∀ᶠ s in 𝓝 t, fraction s ∈ Ioo 0 1 ∧
        fraction s*x s=x (u s) ∧ fraction s*y s=y (u s)) ∧
      (∀ᶠ v in 𝓝 i, ∀ s, y v/x v=y s/x s → v=u s) ∧
      HasDerivAt (fun s => fraction s*(z s-p*y s)-(z (u s)-p*y (u s)))
        (p*ld*(1-p)) t := by
  obtain ⟨u,f,hu,hf,du,_df,project,unique,height⟩ :=
    projected_shortcut_crossing_with_fraction_derivative x y z hp nz cx cy cz
      xi yi zi xt yt zt dyi dzi dyt dzt
  exact ⟨u,f,hu,hf,du,project,unique,height⟩

theorem physical_side_sign {H : ℝ → ℝ} {t p ld : ℝ} (hp : p ∈ Ioo 0 1)
    (nz : ld≠0) (zero : H t=0) (der : HasDerivAt H (p*ld*(1-p)) t) :
    ∀ᶠ s in 𝓝[≠] t, 0 < (s-t)*(ld*H s) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (der.const_mul ld)
  have positive : 0<ld*(p*ld*(1-p)) := by
    rw [show ld*(p*ld*(1-p))=p*ld^2*(1-p) by ring]
    exact mul_pos (mul_pos hp.1 (sq_pos_of_ne_zero nz)) (sub_pos.mpr hp.2)
  filter_upwards [h.eventually ((isOpen_Ioi (a := (0:ℝ))).mem_nhds positive),self_mem_nhdsWithin] with s hq ne
  have sn : s-t ≠ 0 := sub_ne_zero.mpr (show s≠t from ne)
  change 0 < (s-t)⁻¹*(ld*H s-ld*H t) at hq
  rw [zero,mul_zero,sub_zero] at hq
  have eq : (s-t)*(ld*H s) = (s-t)^2*((s-t)⁻¹*(ld*H s)) := by field_simp [sn] <;> ring
  rw [eq]; exact mul_pos (sq_pos_of_ne_zero sn) hq

end
end Trefoil.Nondevelopable
