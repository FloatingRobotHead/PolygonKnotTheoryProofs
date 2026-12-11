import TrexagonCompat
import RegularSourceSide

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

structure ScaledEndpoint (f : ℝ → Space) (X Y Z : ℝ) : Prop where
  longitudinal : Tendsto (fun e => f e 0) (𝓝[>] 0) (𝓝 X)
  transverse : Tendsto (fun e => f e 1 / e) (𝓝[>] 0) (𝓝 Y)
  vertical : Tendsto (fun e => f e 2 / e^2) (𝓝[>] 0) (𝓝 Z)

theorem connector_source_side
    {K : AnalyticKnot} {i x p AX AY AZ BX BY BZ : ℝ}
    {A B : ℝ → Space}
    (branch : LateralHit K i x p)
    (left : ScaledEndpoint A AX AY AZ) (right : ScaledEndpoint B BX BY BZ)
    (distinct : BX ≠ AX)
    (nonzero : (1-(x-AX)/(BX-AX))*AZ + ((x-AX)/(BX-AX))*BZ -
      (((1-(x-AX)/(BX-AX))*AY + ((x-AX)/(BX-AX))*BY)^2)/(p-x) ≠ 0) :
    let C := (1-(x-AX)/(BX-AX))*AZ + ((x-AX)/(BX-AX))*BZ -
      (((1-(x-AX)/(BX-AX))*AY + ((x-AX)/(BX-AX))*BY)^2)/(p-x)
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (A w.1) (B w.1) u) 0 = K.curve (i+w.2) 0 →
        (edge (A w.1) (B w.1) u) 1 = K.curve (i+w.2) 1 →
        0 < C*((edge (A w.1) (B w.1) u) 2-K.curve (i+w.2) 2) := by
  let F := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 (0:ℝ))
  let θ := (x-AX)/(BX-AX)
  let U (w : ℝ × ℝ) := (K.curve (i+w.2) 0-A w.1 0)/(B w.1 0-A w.1 0)
  let Y (w : ℝ × ℝ) := (1-U w)*(A w.1 1/w.1)+U w*(B w.1 1/w.1)
  let Z (w : ℝ × ℝ) := (1-U w)*(A w.1 2/w.1^2)+U w*(B w.1 2/w.1^2)
  let R (w : ℝ × ℝ) := branch.height w.2/(branch.velocity w.2)^2
  let C := (1-θ)*AZ+θ*BZ-((1-θ)*AY+θ*BY)^2/(p-x)
  have ax := left.longitudinal.comp (tendsto_fst : Tendsto Prod.fst F (𝓝[>] 0))
  have bx := right.longitudinal.comp (tendsto_fst : Tendsto Prod.fst F (𝓝[>] 0))
  have xc : ContinuousAt (fun h : ℝ => K.curve (i+h) 0) 0 :=
    (K.coordAt 0 i).continuousAt.comp_of_eq
      (continuousAt_const.add continuousAt_id) (add_zero _)
  have ix : Tendsto (fun w : ℝ × ℝ => K.curve (i+w.2) 0) F (𝓝 x) := by
    simpa only [add_zero,branch.level] using! xc.tendsto.comp
      (tendsto_snd : Tendsto Prod.snd F (𝓝 0))
  have ulim : Tendsto U F (𝓝 θ) := (ix.sub ax).div (bx.sub ax) (sub_ne_zero.mpr distinct)
  have ylim : Tendsto Y F (𝓝 ((1-θ)*AY+θ*BY)) :=
    (((tendsto_const_nhds (x:=1)).sub ulim).mul (left.transverse.comp tendsto_fst)).add
      (ulim.mul (right.transverse.comp tendsto_fst))
  have zlim : Tendsto Z F (𝓝 ((1-θ)*AZ+θ*BZ)) :=
    (((tendsto_const_nhds (x:=1)).sub ulim).mul (left.vertical.comp tendsto_fst)).add
      (ulim.mul (right.vertical.comp tendsto_fst))
  have rlim : Tendsto R F (𝓝 (1/(p-x))) :=
    by
      have c := branch.ht_cont.div (branch.vel_cont.pow 2) (pow_ne_zero 2 branch.transverse)
      have value : branch.height 0/(branch.velocity 0)^2=1/(p-x) := by
        rw [branch.quadratic,div_right_comm,div_self (pow_ne_zero 2 branch.transverse)]
      have h : Tendsto (fun h => branch.height h/(branch.velocity h)^2) (𝓝 0)
          (𝓝 (branch.height 0/(branch.velocity 0)^2)) := c.tendsto
      rw [value] at h
      exact h.comp (tendsto_snd : Tendsto Prod.snd F (𝓝 0))
  have limit : Tendsto (fun w => Z w-R w*(Y w)^2) F (𝓝 C) := by
    have value : (1-θ)*AZ+θ*BZ-(1/(p-x))*((1-θ)*AY+θ*BY)^2=C := by
      dsimp [C]; ring
    rw [←value]
    exact zlim.sub (rlim.mul (ylim.pow 2))
  have cp : 0<C*C := mul_self_pos.mpr nonzero
  have positive := ((tendsto_const_nhds (x:=C)).mul limit).eventually (Ioi_mem_nhds cp)
  have separation := (bx.sub ax).eventually_ne (sub_ne_zero.mpr distinct)
  have germ := (tendsto_snd : Tendsto Prod.snd F (𝓝 0)).eventually branch.germ
  have vpos := branch.vel_cont.eventually_ne branch.transverse
  have epos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
  filter_upwards [positive,separation,germ,epos.prod_mk vpos] with w pos sep fact off
  intro u xeq yeq
  have up : u=U w := by
    apply (eq_div_iff sep).mpr
    change u*(B w.1 0-A w.1 0)=K.curve (i+w.2) 0-A w.1 0
    simp only [edge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at xeq
    linarith
  have algebra :
      C*((edge (A w.1) (B w.1) u) 2-K.curve (i+w.2) 2) =
        (C*(Z w-R w*(Y w)^2))*w.1^2 := by
    simp only [edge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at yeq ⊢
    dsimp [Z,Y]
    rw [←up]
    have e0 : w.1≠0 := (show 0<w.1 from off.1).ne'
    rw [show (1-u)*(A w.1 1/w.1)+u*(B w.1 1/w.1)=K.curve (i+w.2) 1/w.1 by
      rw [←yeq]; ring]
    have exact_height : R w*(K.curve (i+w.2) 1)^2=K.curve (i+w.2) 2 := by
      dsimp [R]
      rw [fact.1,fact.2]
      field_simp [off.2] <;> ring
    calc
      _ = C*((1-u)*A w.1 2+u*B w.1 2-R w*(K.curve (i+w.2) 1)^2) := by rw [exact_height]
      _ = _ := by field_simp [e0]
  rw [algebra]
  exact mul_pos pos (sq_pos_of_pos off.1)

end
end Trefoil.Cone
