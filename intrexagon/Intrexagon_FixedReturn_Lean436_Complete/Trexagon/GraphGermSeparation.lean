import TrexagonCompat
import AxisPreservingMotion
import EndpointBall

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem two_dual_coordinates {U V : Space} (ind : LinearIndependent ℝ ![U,V]) :
    ∃p q : Space →L[ℝ] ℝ,p U=1 ∧ p V=0 ∧ q U=0 ∧ q V=1 := by
  let L := Fintype.linearCombination ℝ (![U,V] : Fin 2 → Space)
  obtain ⟨N,left⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ind.fintypeLinearCombination_injective)
  have col (j : Fin 2) : N ((![U,V] : Fin 2 → Space) j)=Pi.single j 1 := by
    have eq := LinearMap.congr_fun left (Pi.single j 1)
    simpa [L,Fintype.linearCombination_apply_single] using! eq
  let c := N.toContinuousLinearMap
  let p : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp c
  let q : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj 1).comp c
  refine ⟨p,q,?_,?_,?_,?_⟩
  · simpa [p,c] using! congrArg (fun z : Fin 2 → ℝ => z 0) (col 0)
  · simpa [p,c] using! congrArg (fun z : Fin 2 → ℝ => z 0) (col 1)
  · simpa [q,c] using! congrArg (fun z : Fin 2 → ℝ => z 1) (col 0)
  · simpa [q,c] using! congrArg (fun z : Fin 2 → ℝ => z 1) (col 1)

theorem transverse_germs_separated {f g : ℝ → Space} {U V : Space}
    (same : f 0=g 0) (hf : HasDerivAt f U 0) (hg : HasDerivAt g V 0)
    (ind : LinearIndependent ℝ ![U,V]) :
    ∃δ>0,∃C>0,∀s∈Icc (0:ℝ) δ,∀t∈Icc (0:ℝ) δ,
      s+t≤C*dist (f s) (g t) := by
  obtain ⟨p,q,pu,pv,qu,qv⟩ := two_dual_coordinates ind
  have close {F : ℝ → Space} {W : Space} (hd : HasDerivAt F W 0)
      (r : Space →L[ℝ] ℝ) :
      ∀ᶠs in 𝓝 (0:ℝ),|r (dslope F 0 s)-r W|<(1/4:ℝ) := by
    have ct : ContinuousAt (fun s => |r (dslope F 0 s)-r W|) 0 :=
      ((r.continuous.continuousAt.comp
        (continuousAt_dslope_same.mpr hd.differentiableAt)).sub continuousAt_const).abs
    apply ct.eventually_lt_const
    simp [dslope_same,hd.deriv]
  have nearby := ((close hf p).and (close hf q)).and ((close hg p).and (close hg q))
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp nearby
  let C : ℝ := 2*(‖p‖+‖q‖+1)
  refine ⟨d/2,half_pos dp,C,by dsimp [C];positivity,?_⟩
  intro s hs t ht
  have near (x : ℝ) (hx : x∈Icc (0:ℝ) (d/2)) : dist x 0<d := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self dp)
  have sf := (inside (near s hs)).1
  have tg := (inside (near t ht)).2
  simp only [pu,qu,pv,qv,sub_zero] at sf tg
  have sp := abs_lt.mp sf.1
  have sq := abs_lt.mp sf.2
  have tp := abs_lt.mp tg.1
  have tq := abs_lt.mp tg.2
  have diff : f s-g t=s • dslope f 0 s-t • dslope g 0 t := by
    have fe := sub_smul_dslope f 0 s
    have ge := sub_smul_dslope g 0 t
    simp only [sub_zero] at fe ge
    rw [fe,ge,same]
    abel
  have pf : p (f s-g t)=s*p (dslope f 0 s)-t*p (dslope g 0 t) := by
    rw [diff,map_sub,map_smul,map_smul]
    rfl
  have qf : q (f s-g t)=s*q (dslope f 0 s)-t*q (dslope g 0 t) := by
    rw [diff,map_sub,map_smul,map_smul]
    rfl
  have pLow : s-(s+t)/4≤p (f s-g t) := by
    rw [pf]
    have first := mul_nonneg hs.1 (show 0≤p (dslope f 0 s)-3/4 by linarith [sp.1])
    have second := mul_nonneg ht.1 (show 0≤1/4-p (dslope g 0 t) by linarith [tp.2])
    nlinarith
  have qHigh : q (f s-g t)≤ -t+(s+t)/4 := by
    rw [qf]
    have first := mul_nonneg hs.1 (show 0≤1/4-q (dslope f 0 s) by linarith [sq.2])
    have second := mul_nonneg ht.1 (show 0≤q (dslope g 0 t)-3/4 by linarith [tq.1])
    nlinarith
  have pb : |p (f s-g t)|≤‖p‖*dist (f s) (g t) := by
    simpa only [Real.norm_eq_abs,dist_eq_norm] using! p.le_opNorm (f s-g t)
  have qb : |q (f s-g t)|≤‖q‖*dist (f s) (g t) := by
    simpa only [Real.norm_eq_abs,dist_eq_norm] using! q.le_opNorm (f s-g t)
  have pa := le_abs_self (p (f s-g t))
  have qa := neg_le_abs (q (f s-g t))
  dsimp [C]
  nlinarith [dist_nonneg (x:=f s) (y:=g t)]

end
end Trefoil.GraphMotion
