import TrexagonCompat
import RegularActualGraphSide

namespace Trefoil.Developable
open Set Filter
open scoped Topology

theorem regular_site_same_side_of_coefficient {x α β : ℝ} (hx : 0<x)
    (nonzero : α-x*β≠0) (D : LateralGerm 1 α) (I : LateralGerm x β) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0),
      ∀ u : ℝ, I.x w.2=u*D.x w.1 → I.y w.2=u*D.y w.1 → D.y w.1≠0 →
        0<(α-x*β)*(u*D.z w.1-I.z w.2) := by
  let F := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝[≠] (0:ℝ))
  have dx : Tendsto (fun w : ℝ × ℝ => D.x w.1) F (𝓝 1) :=
    D.x_limit.comp tendsto_fst
  have ix : Tendsto (fun w : ℝ × ℝ => I.x w.2) F (𝓝 x) :=
    I.x_limit.comp tendsto_snd
  have dz := (D.x_limit.mul D.height_limit).comp
    (tendsto_fst : Tendsto Prod.fst F (𝓝[≠] (0:ℝ)))
  have iz := (I.x_limit.mul I.height_limit).comp
    (tendsto_snd : Tendsto Prod.snd F (𝓝[≠] (0:ℝ)))
  have diff : Tendsto (fun w : ℝ × ℝ =>
      D.x w.1*(D.z w.1/(D.y w.1)^2)-I.x w.2*(I.z w.2/(I.y w.2)^2))
      F (𝓝 (α-x*β)) := by
    simpa only [Function.comp_def,Pi.mul_apply,one_mul] using! dz.sub iz
  have sign := ((tendsto_const_nhds (x := α-x*β)).mul diff).eventually
    (Ioi_mem_nhds (mul_self_pos.mpr nonzero))
  filter_upwards [sign,dx.eventually (Ioi_mem_nhds zero_lt_one),
    ix.eventually (Ioi_mem_nhds hx)] with w hs hd hi
  intro u xeq yeq nz
  change 0<D.x w.1 at hd
  change 0<I.x w.2 at hi
  change 0<(α-x*β)*(D.x w.1*(D.z w.1/(D.y w.1)^2)-
    I.x w.2*(I.z w.2/(I.y w.2)^2)) at hs
  have up : 0<u := (mul_pos_iff_of_pos_right hd).mp (xeq ▸ hi)
  have eq : (α-x*β)*(u*D.z w.1-I.z w.2)=
      ((α-x*β)*(D.x w.1*(D.z w.1/(D.y w.1)^2)-
      I.x w.2*(I.z w.2/(I.y w.2)^2)))*((u*(D.y w.1)^2)/D.x w.1) := by
    rw [xeq,yeq]
    field_simp [nz,up.ne',hd.ne'] <;> ring
  exact eq.symm ▸ mul_pos hs (div_pos (mul_pos up (sq_pos_of_ne_zero nz)) hd)

end Trefoil.Developable

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

theorem regular_source_same_side_general {K : AnalyticKnot} {t i x pD pI : ℝ}
    (hx : 0<x) (nonzero : 1/(pD-1)-x*(1/(pI-x))≠0)
    (terminal : LateralHit K t 1 pD) (site : LateralHit K i x pI) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0),
      ∀ u : ℝ,
        K.curve (i+w.2) 0=u*K.curve (t+w.1) 0 →
        K.curve (i+w.2) 1=u*K.curve (t+w.1) 1 →
        0<(1/(pD-1)-x*(1/(pI-x)))*(u*K.curve (t+w.1) 2-K.curve (i+w.2) 2) := by
  have side := Developable.regular_site_same_side_of_coefficient hx nonzero
    terminal.toLateralGerm site.toLateralGerm
  filter_upwards [side,terminal.transverse_eventually.prod_mk
    (Filter.Eventually.of_forall (fun _ : ℝ => True.intro))] with w comparison nonzeroY
  exact fun u xeq yeq => comparison u xeq yeq nonzeroY.1

theorem regular_return_edge_same_side_general {K : AnalyticKnot} {a t i x pD pI : ℝ}
    (anchor : K.curve a=0) (hx : 0<x)
    (nonzero : 1/(pD-1)-x*(1/(pI-x))≠0)
    (terminal : LateralHit K t 1 pD) (site : LateralHit K i x pI) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0),
      ∀ u : ℝ,
        (edge (K.curve a) (K.curve (t+w.1)) u) 0=K.curve (i+w.2) 0 →
        (edge (K.curve a) (K.curve (t+w.1)) u) 1=K.curve (i+w.2) 1 →
        0<(1/(pD-1)-x*(1/(pI-x)))*
          ((edge (K.curve a) (K.curve (t+w.1)) u) 2-K.curve (i+w.2) 2) := by
  have coordinate (s u : ℝ) (j : Fin 3) :
      (edge (K.curve a) (K.curve s) u) j=u*K.curve s j := by
    simp [edge,anchor,PiLp.add_apply,PiLp.smul_apply]
  filter_upwards [regular_source_same_side_general hx nonzero terminal site] with w comparison
  intro u xeq yeq
  simp only [coordinate] at xeq yeq ⊢
  exact comparison u xeq.symm yeq.symm

theorem regular_general_graph_side_window {K : AnalyticKnot} {a t i x pD pI : ℝ}
    (anchor : K.curve a=0) (hx : x∈Ioo (0:ℝ) 1)
    (terminal : LateralHit K t 1 pD) (site : LateralHit K i x pI)
    (nonzero : 1/(pD-1)-x*(1/(pI-x))≠0) :
    let k := 1/(pD-1)-x*(1/(pI-x))
    ∃ η > (0:ℝ), ∀ B : LateralGraphBox K i, i-η < B.l → B.r < i+η →
      ∀ᶠ s in 𝓝[≠] t,
        (∀ z : Time, B.returnFraction (s,z)∈Ioo (0:ℝ) 1 ∧
          B.chart (edge (K.curve a) (K.curve s) (B.returnFraction (s,z)))=
            (z.val,B.returnGraph (s,z)) ∧ ‖B.returnGraph (s,z)‖<1) ∧
        ∀ z : Time, (B.returnGraph (s,z)-B.sourceGraph z).re=0 →
          0<k*(B.returnGraph (s,z)-B.sourceGraph z).im := by
  let k := 1/(pD-1)-x*(1/(pI-x))
  obtain ⟨U,hU,V,hV,comparison⟩ := Filter.eventually_prod_iff.mp
    (regular_source_same_side_general hx.1 nonzero terminal site)
  obtain ⟨δ,hδ,within⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hV)
  refine ⟨δ,hδ,?_⟩
  intro B closeL closeR
  have shift : Tendsto (fun s : ℝ => s-t) (𝓝[≠] t) (𝓝[≠] 0) := by
    simpa using! ((hasDerivAt_id t).sub_const t).tendsto_nhdsNE (by norm_num : (1:ℝ)≠0)
  filter_upwards [(B.return_exact anchor terminal).filter_mono nhdsWithin_le_nhds,
    shift.eventually hU,shift.eventually terminal.transverse_eventually]
    with s actual terminalNear terminalNonzero
  refine ⟨actual,?_⟩
  intro z zeroReal
  let u := B.returnFraction (s,z)
  let j : ℝ := B.source z
  have yEq : K.curve j 1=u*K.curve s 1 := by
    have coordinate : (B.returnGraph (s,z)-B.sourceGraph z).re=
        u*K.curve s 1-K.curve j 1 := by
      simp [LateralGraphBox.returnGraph,LateralGraphBox.sourceGraph,u,j,Complex.smul_re]
    rw [coordinate] at zeroReal
    linarith
  have notSite : j≠i := by
    intro eq
    have at0 := site.germ.self_of_nhds
    have y0 : K.curve i 1=0 := by simpa using! at0.1
    have nz : K.curve s 1≠0 := by simpa using! terminalNonzero
    rw [eq,y0] at yEq
    exact mul_ne_zero (actual z).1.1.ne' nz yEq.symm
  have sourceNear : V (j-i) := by
    apply within
    · rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      have hj := (B.source z).property
      change B.l≤j ∧ j≤B.r at hj
      constructor <;> linarith [hj.1,hj.2,closeL,closeR]
    · exact sub_ne_zero.mpr notSite
  have chordFront := congrArg Prod.fst (actual z).2.1
  change (edge (K.curve a) (K.curve s) u 0+
    B.shear*edge (K.curve a) (K.curve s) u 1-B.L)/(B.R-B.L)=z.val at chordFront
  simp only [edge,anchor,smul_zero,zero_add,PiLp.smul_apply,smul_eq_mul] at chordFront
  have frontEq := (div_eq_iff (sub_pos.mpr B.gap).ne').mp chordFront
  have sourceFront := B.longitudinal z
  change K.curve j 0+B.shear*K.curve j 1=B.L+(B.R-B.L)*z.val at sourceFront
  have xEq : K.curve j 0=u*K.curve s 0 := by
    rw [yEq] at sourceFront
    nlinarith [frontEq]
  have sign := comparison terminalNear sourceNear u
    (by simpa using! xEq) (by simpa using! yEq)
  have coordinate : (B.returnGraph (s,z)-B.sourceGraph z).im=
      u*K.curve s 2-K.curve j 2 := by
    simp [LateralGraphBox.returnGraph,LateralGraphBox.sourceGraph,u,j,Complex.smul_im]
  rw [coordinate]
  simpa [k] using! sign

end
end Trefoil.Cone
