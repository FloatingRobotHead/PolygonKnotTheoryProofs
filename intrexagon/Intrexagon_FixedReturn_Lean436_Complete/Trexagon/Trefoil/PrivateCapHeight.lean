import TrexagonCompat
import Trefoil.PrivateSurgeryPhysical
import Trefoil.CompactCapTransport

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
open private coord_axes from RulingWallFrame
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} (F : WallData K a t)

include F in

theorem private_cap_height (j : Site (K:=K) (a:=a) (d:=t)) :
    ∃ (p : Space →L[ℝ] ℝ) (d : ℝ), 0<d ∧ StrictMonoOn (p ∘ K.curve) (ball j.val d) ∧
      ∀ᶠ z : Marks in 𝓝 ((a,j.val),(j.val,t)), ∀ b : Bool,
        p (ProtectedCube.cutEnds (K:=K) b z).2 < p (ProtectedCube.cutEnds (K:=K) b z).1 := by
  obtain ⟨v,tangent⟩ := F.tangent j.val j.property
  let l := F.speed j.val
  let p : Space →L[ℝ] ℝ := ((1+v)/l) • F.toRulingFrame.coord 1 - F.toRulingFrame.coord 0
  have axes (k h : Fin 3) := coord_axes F.toRulingFrame k h
  have ax : p (K.curve t-K.curve a)= -1 := by
    change ((1+v)/l)*F.toRulingFrame.coord 1 (K.curve t-K.curve a)-F.toRulingFrame.coord 0 (K.curve t-K.curve a)=_
    rw [show F.toRulingFrame.coord 1 (K.curve t-K.curve a)=0 from axes 1 0,
        show F.toRulingFrame.coord 0 (K.curve t-K.curve a)=1 from axes 0 0]
    ring
  have u : p F.U=(1+v)/l := by
    change _*F.toRulingFrame.coord 1 F.U-F.toRulingFrame.coord 0 F.U=_
    rw [show F.toRulingFrame.coord 1 F.U=1 from axes 1 1,show F.toRulingFrame.coord 0 F.U=0 from axes 0 1]
    ring
  have w : p F.W=0 := by
    change _*F.toRulingFrame.coord 1 F.W-F.toRulingFrame.coord 0 F.W=_
    rw [show F.toRulingFrame.coord 1 F.W=0 from axes 1 2,show F.toRulingFrame.coord 0 F.W=0 from axes 0 2]
    ring
  have slope : p (deriv K.curve j.val)=1 := by
    rw [tangent,map_add,map_smul,map_smul,map_add,map_smul,ax,u,w]
    change v*(-1)+l*((1+v)/l+_*0)=1
    have ln : l≠0 := F.nonzero _ j.property
    field_simp <;> ring
  let f := p ∘ K.curve
  have smooth : ContDiff ℝ 1 f := p.contDiff.comp (K.analytic.contDiff (n:=1))
  have atj : deriv f j.val=1 := ((p.hasFDerivAt.comp_hasDerivAt _
    (K.analytic j.val trivial).differentiableAt.hasDerivAt).deriv).trans slope
  have near : ∀ᶠ x in 𝓝 j.val, 0<deriv f x :=
    ((smooth.continuous_deriv le_rfl).tendsto _).eventually_const_lt (by rw [atj]; norm_num)
  obtain ⟨d,dp,all⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨p,d,dp,strictMonoOn_of_deriv_pos (convex_ball j.val d) smooth.continuous.continuousOn
    (fun x hx => all (interior_subset hx)),?_⟩
  have diff : p (K.curve t)-p (K.curve a)= -1 := by rw [←map_sub,ax]
  have hit := congrArg p (F.hit j.val j.property)
  simp only [edge,map_add,map_smul,smul_eq_mul] at hit
  have pos := F.frac j.val j.property
  have atI : p (K.curve j.val)=p (K.curve a)-F.x j.val := by rw [show p (K.curve t)=p (K.curve a)-1 by linarith] at hit; linarith only [hit]
  have cf := p.continuous.comp (K.analytic.contDiff (n:=1)).continuous
  apply eventually_all.mpr
  intro b
  cases b
  · change ∀ᶠ z : Marks in 𝓝 ((a,j.val),(j.val,t)), p (K.curve z.1.2)<p (K.curve z.1.1)
    exact ((cf.comp continuous_fst.snd).continuousAt.eventually_lt
      (cf.comp continuous_fst.fst).continuousAt (by dsimp; rw [atI]; linarith [pos.1]))
  · change ∀ᶠ z : Marks in 𝓝 ((a,j.val),(j.val,t)), p (K.curve z.2.2)<p (K.curve z.2.1)
    exact ((cf.comp continuous_snd.snd).continuousAt.eventually_lt
      (cf.comp continuous_snd.fst).continuousAt (by dsimp; rw [atI]; linarith [pos.2]))

end
end Trefoil.Nondevelopable.WallData
