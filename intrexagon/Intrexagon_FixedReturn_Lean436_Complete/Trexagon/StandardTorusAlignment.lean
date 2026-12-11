import TrexagonCompat
import StandardTorusCrossings
import Trefoil.PlaneMotion

namespace Trefoil.Diagram.StandardMatch
open Set Real
noncomputable section

theorem align_motion (S : Set Space) :
    AmbientIsotopic S ((fun p => liftPoint (align (planar p)) (p 2)) '' S) := by
  let a (t : Time) := 1+2159*(t:ℝ)
  let b (t : Time) := 2960*(t:ℝ)
  let c (t : Time) := -(1360*√3*(t:ℝ))
  let d (t : Time) := 1-(t:ℝ)+1360*√3*(t:ℝ)
  let k (t : Time) := a t*d t-b t*c t
  have a0 (t : Time) : 0<a t := by dsimp [a]; nlinarith [t.property.1]
  have d0 (t : Time) : 0<d t := by
    dsimp [d]
    have pos : 1 ≤ √3 := by nlinarith [sqrt_nonneg 3, sq_sqrt (by norm_num : (0:ℝ)≤3)]
    nlinarith [mul_nonneg (sub_nonneg.mpr pos) t.property.1,t.property.1]
  have k0 (t : Time) : k t ≠ 0 := by
    dsimp [k]
    apply ne_of_gt
    have pos := mul_pos (a0 t) (d0 t)
    suffices h : b t*c t ≤ 0 by linarith only [pos,h]
    apply mul_nonpos_of_nonneg_of_nonpos
    · dsimp [b]; exact mul_nonneg (by norm_num) t.property.1
    · dsimp [c]; exact neg_nonpos.mpr (mul_nonneg (by positivity) t.property.1)
  let F (t : Time) (p : Plane) : Plane :=
    (a t*p.1+b t*p.2-320*(t:ℝ), c t*p.1+d t*p.2)
  let G (t : Time) (p : Plane) : Plane :=
    ((d t*(p.1+320*(t:ℝ))-b t*p.2)/k t,(-c t*(p.1+320*(t:ℝ))+a t*p.2)/k t)
  have cf : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry,F,a,b,c,d]; fun_prop
  have cg : Continuous (Function.uncurry G) := by
    have ck : Continuous k := by dsimp [k,a,b,c,d]; fun_prop
    have cn1 : Continuous (fun x : Time × Plane => d x.1*(x.2.1+320*(x.1:ℝ))-b x.1*x.2.2) := by
      dsimp only [a,b,c,d]; fun_prop
    have cn2 : Continuous (fun x : Time × Plane => -c x.1*(x.2.1+320*(x.1:ℝ))+a x.1*x.2.2) := by
      dsimp only [a,b,c,d]; fun_prop
    exact (cn1.div (ck.comp continuous_fst) (fun x => k0 x.1)).prodMk
      (cn2.div (ck.comp continuous_fst) (fun x => k0 x.1))
  let H (t : Time) : Plane ≃ₜ Plane := {
    toFun := F t
    invFun := G t
    left_inv := fun p => by
      apply Prod.ext <;> dsimp [F,G] <;> field_simp [k0 t] <;> dsimp [k] <;> ring
    right_inv := fun p => by
      apply Prod.ext <;> dsimp [F,G] <;> field_simp [k0 t] <;> dsimp [k] <;> ring
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  have start (x : Plane) : H 0 x=x := by change F 0 x=x; simp [F,a,b,c,d]
  have stop (x : Plane) : H 1 x=align x := by
    change F 1 x=align x
    apply Prod.ext <;> dsimp [F,align,a,b,c,d] <;> norm_num <;> ring
  simpa only [stop] using! lift_plane_motion H cf cg start S

end
end Trefoil.Diagram.StandardMatch
