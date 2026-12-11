import TrexagonCompat
import Trefoil.ClassifiedFocusCoordinates

namespace Trefoil.FocusCases
open Set Filter Cone
open scoped Topology
noncomputable section
open private angleY angleZ cont_angleY from Trefoil.AdverseFocusSectorSelection
open private angular_graph from Trefoil.AdverseFocusLaterSector

structure ReturnCrossing (K : AnalyticKnot) (a t j x : ℝ) where
  time : ℝ → ℝ
  fraction : ℝ → ℝ
  time_analytic : AnalyticAt ℝ time 0
  fraction_analytic : AnalyticAt ℝ fraction 0
  at_zero : time 0=j ∧ fraction 0=x
  projected : ∀ᶠ h in 𝓝 (0:ℝ), fraction h∈Ioo (0:ℝ) 1 ∧
    ∀ i : Fin 3, i<2 → edge (K.curve a) (K.curve (t+h)) (fraction h) i=K.curve (time h) i

noncomputable def ReturnCrossing.gap {K : AnalyticKnot} {a t j x : ℝ}
    (P : ReturnCrossing K a t j x) (h : ℝ) :=
  edge (K.curve a) (K.curve (t+h)) (P.fraction h) 2-K.curve (P.time h) 2

open private along from Trefoil.AdverseFocusSectorSelection

private theorem crossing_graph {K : AnalyticKnot} {a t j x p : ℝ}
    (A : K.curve a=0) (T : K.curve t=toSpace (1,0,0))
    (J : LateralHit K j x p) (hx : x∈Ioo (0:ℝ) 1) (off : p≠x) :
    ∃ (P : ReturnCrossing K a t j x) (B : ℝ → ℝ),
      ContinuousAt B 0 ∧ B 0=x*(x/(p-x)) ∧
      ∀ᶠ h in 𝓝 (0:ℝ), P.gap h=P.fraction h*K.curve (t+h) 2-
        B h*(K.curve (t+h) 1 / K.curve (t+h) 0)^2 := by
  obtain ⟨time,f,R,ta,t0,_,rc,r0,graph⟩ := angular_graph J hx.1 off
  let X (h : ℝ) := K.curve (t+h) 0
  let Y (h : ℝ) := K.curve (t+h) 1
  let theta (h : ℝ) := Y h/X h
  have x0 : X 0=1 := by simp only [X,add_zero,T]; rfl
  have y0 : Y 0=0 := by simp only [Y,add_zero,T]; rfl
  have at0 : theta 0=0 := by simp [theta,x0,y0]
  have ax : AnalyticAt ℝ X 0 := along 0 K
  have at' : AnalyticAt ℝ theta 0 := (along 1 K).div ax (by rw [x0]; norm_num)
  let u (h : ℝ) := time (theta h)
  have au : AnalyticAt ℝ u 0 := ta.comp_of_eq at' at0
  have u0 : u 0=j := by simp [u,at0,t0]
  let V (h : ℝ) := K.curve (u h) 0
  have av : AnalyticAt ℝ V 0 := (K.coordAt 0 j).comp_of_eq au u0
  have v0 : V 0=x := by simp [V,u0,J.level]
  let w (h : ℝ) := V h/X h
  have aw : AnalyticAt ℝ w 0 := av.div ax (by rw [x0]; norm_num)
  have w0 : w 0=x := by simp [w,v0,x0]
  have near := (at0 ▸ at'.continuousAt.tendsto).eventually graph
  have vals : ∀ᶠ h in 𝓝 (0:ℝ), w h∈Ioo (0:ℝ) 1 ∧ X h≠0 ∧ V h≠0 := by
    exact (aw.continuousAt.eventually (isOpen_Ioo.mem_nhds (w0.symm ▸ hx))).and
      ((ax.continuousAt.eventually_ne (by rw [x0]; norm_num)).and (av.continuousAt.eventually_ne (v0 ▸ hx.1.ne')))
  let P : ReturnCrossing K a t j x :=
    {time:=u, fraction:=w,time_analytic:=au,fraction_analytic:=aw,at_zero:=⟨u0,w0⟩
     projected:=by
       filter_upwards [near,vals] with h g val
       refine ⟨val.1,?_⟩
       intro i hi
       rw [A,edge,smul_zero,zero_add,PiLp.smul_apply,smul_eq_mul]
       have eq : K.curve (u h) 1/V h=Y h/X h := g.1
       fin_cases i
       · exact div_mul_cancel₀ _ val.2.1
       · change V h/X h*Y h=K.curve (u h) 1
         field_simp [val.2.1,val.2.2] at eq ⊢
         linarith only [eq]
       · exact False.elim ((lt_irrefl (2:Fin 3)) hi) }
  let B (h : ℝ) := V h*R (theta h)
  refine ⟨P,B,av.continuousAt.mul (rc.comp_of_eq at'.continuousAt at0),?_,?_⟩
  · change V 0*R (theta 0)=_; rw [v0,at0,r0]

  · filter_upwards [near,vals] with h g val
    have z : K.curve (u h) 2/V h=R (theta h)*(theta h)^2 := g.2.1.trans g.2.2
    have zz := (div_eq_iff val.2.2).mp z
    change edge (K.curve a) (K.curve (t+h)) (w h) 2-_=_
    rw [A,edge,smul_zero,zero_add,PiLp.smul_apply,smul_eq_mul,zz]
    change _ - (R _ * (theta h)^2)*V h = _ - (V h*R _)*(theta h)^2
    ring

theorem ordinary_terminal_gap {K : AnalyticKnot} {a t j x p : ℝ}
    (A : K.curve a=0) (T : LateralHit K t 1 p)
    (J : LateralHit K j x p) (hx : x∈Ioo (0:ℝ) 1) (xp : x≠p) (pt : p≠1) (pn : p≠0) :
    ∃ (P : ReturnCrossing K a t j x) (c : ℝ → ℝ), ContinuousAt c 0 ∧
      c 0=(T.velocity 0)^2*x*p*(1-x)/((p-1)*(p-x)) ∧ c 0≠0 ∧
      ∀ᶠ h in 𝓝 (0:ℝ), P.gap h=h^2*c h := by
  obtain ⟨P,B,cb,b0,eq⟩ := crossing_graph A (lateral_at_rail T) J hx xp.symm
  let X (h : ℝ) := K.curve (t+h) 0
  have x0 : X 0=1 := by simp only [X,add_zero,T.level]
  have cx : ContinuousAt X 0 := (along 0 K).continuousAt
  let c (h : ℝ) := P.fraction h*T.height h-B h*(T.velocity h/X h)^2
  have c0 : c 0=(T.velocity 0)^2*x*p*(1-x)/((p-1)*(p-x)) := by
    dsimp only [c]; rw [P.at_zero.2,T.quadratic,b0,x0,div_one]
    field_simp [sub_ne_zero.mpr pt,sub_ne_zero.mpr xp.symm] <;> ring
  refine ⟨P,c,(P.fraction_analytic.continuousAt.mul T.ht_cont).sub
    (cb.mul ((T.vel_cont.div cx (x0 ▸ one_ne_zero)).pow 2)),c0,?_,?_⟩
  · rw [c0]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 T.transverse) hx.1.ne') pn)
      (sub_ne_zero.mpr hx.2.ne')) (mul_ne_zero (sub_ne_zero.mpr pt) (sub_ne_zero.mpr xp.symm))
  · filter_upwards [eq,T.germ] with h val gr
    rw [val,gr.1,gr.2]; dsimp [c,X]; ring

theorem focal_terminal_gap {K : AnalyticKnot} {a t j x : ℝ}
    (A : K.curve a=0) (T : FocalHit K t 1)
    (J : LateralHit K j x 1) (hx : x∈Ioo (0:ℝ) 1) :
    ∃ (P : ReturnCrossing K a t j x) (c : ℝ → ℝ), ContinuousAt c 0 ∧
      c 0=x*T.vertical 0 ∧ c 0≠0 ∧ ∀ᶠ h in 𝓝 (0:ℝ), P.gap h=h^3*c h := by
  obtain ⟨P,B,cb,_,eq⟩ := crossing_graph A T.at_rail J hx hx.2.ne'
  let X (h : ℝ) := K.curve (t+h) 0
  have x0 : X 0=1 := by simp only [X,add_zero,T.level]
  have cx : ContinuousAt X 0 := (along 0 K).continuousAt
  let c (h : ℝ) := P.fraction h*T.vertical h-h*B h*(T.lateral h/X h)^2
  have c0 : c 0=x*T.vertical 0 := by simp [c,P.at_zero.2]
  refine ⟨P,c,(P.fraction_analytic.continuousAt.mul T.vert_cont).sub
    ((continuousAt_id.mul cb).mul ((T.lat_cont.div cx (x0 ▸ one_ne_zero)).pow 2)),c0,
    c0 ▸ mul_ne_zero hx.1.ne' T.exits,?_⟩
  filter_upwards [eq,T.germ] with h val gr
  rw [val,gr.1,gr.2]; dsimp [c,X]; ring

end
end Trefoil.FocusCases
