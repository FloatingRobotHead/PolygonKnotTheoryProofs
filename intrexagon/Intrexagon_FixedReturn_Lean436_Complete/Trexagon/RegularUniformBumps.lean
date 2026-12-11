import TrexagonCompat
import RegularExplicitBump

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

theorem regular_graph_side_window {K : AnalyticKnot} {a t i x p : ℝ}
    (anchor : K.curve a=0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x)
    (hx : x ∈ Ioo (0:ℝ) 1)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∃ η > (0:ℝ), ∀ B : LateralGraphBox K i, i-η < B.l → B.r < i+η →
      ∀ᶠ s in 𝓝[≠] t,
        (∀ z : Time, B.returnFraction (s,z) ∈ Ioo (0:ℝ) 1 ∧
          B.chart (edge (K.curve a) (K.curve s) (B.returnFraction (s,z)))=
            (z.val,B.returnGraph (s,z)) ∧ ‖B.returnGraph (s,z)‖ < 1) ∧
        ∀ z : Time, (B.returnGraph (s,z)-B.sourceGraph z).re=0 →
          0 < k*(B.returnGraph (s,z)-B.sourceGraph z).im := by
  let k := p*(1-x)/((p-1)*(p-x))
  obtain ⟨U,hU,V,hV,comparison⟩ := Filter.eventually_prod_iff.mp
    (regular_source_same_side p0 p1 px hx terminal site)
  obtain ⟨δ,hδ,within⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hV)
  refine ⟨δ,hδ,?_⟩
  intro B closeL closeR
  have shift : Tendsto (fun s : ℝ => s-t) (𝓝[≠] t) (𝓝[≠] 0) := by
    simpa using! ((hasDerivAt_id t).sub_const t).tendsto_nhdsNE (by norm_num : (1:ℝ) ≠ 0)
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
  have notSite : j ≠ i := by
    intro eq
    have at0 := site.germ.self_of_nhds
    have y0 : K.curve i 1=0 := by simpa using! at0.1
    have nz : K.curve s 1 ≠ 0 := by simpa using! terminalNonzero
    rw [eq,y0] at yEq
    exact mul_ne_zero (actual z).1.1.ne' nz yEq.symm
  have sourceNear : V (j-i) := by
    apply within
    · rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      have hj := (B.source z).property
      change B.l ≤ j ∧ j ≤ B.r at hj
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

theorem LateralGraphBox.explicit_contact_repair {K : AnalyticKnot} {a t i x p : ℝ}
    (B : LateralGraphBox K i)
    (anchor : K.curve a=0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x)
    (hx : x ∈ Ioo (0:ℝ) 1)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p)
    (event : ∀ᶠ s in 𝓝[≠] t,
      (∀ z : Time, B.returnFraction (s,z) ∈ Ioo (0:ℝ) 1 ∧
        B.chart (edge (K.curve a) (K.curve s) (B.returnFraction (s,z)))=
          (z.val,B.returnGraph (s,z)) ∧ ‖B.returnGraph (s,z)‖ < 1) ∧
      ∀ z : Time, (B.returnGraph (s,z)-B.sourceGraph z).re=0 →
        0 < (p*(1-x)/((p-1)*(p-x)))*(B.returnGraph (s,z)-B.sourceGraph z).im) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∃ ζ > (0:ℝ), ζ < 1/2 ∧ ζ < B.center.val ∧ B.center.val < 1-ζ ∧ ∃ δ > (0:ℝ),
        ∀ l ∈ Ioo (t-δ) t, ∀ r ∈ Ioo t (t+δ),
        ∀ ε > (0:ℝ), |k*ε| < 1 →
          (∀ v : Time × Time,
            B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2) ∈ Ioo (0:ℝ) 1 ∧
            B.chart (edge (K.curve a) (K.curve ((1-v.1.val)*l+v.1.val*r))
              (B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)))=
                (v.2.val,B.returnMovie l r v)) ∧
          EqOn (B.bumpedReturnMovie l r k ε ζ) (B.returnMovie l r) Tangle.boxBoundary ∧
          (∀ v : Time × Time, v.2.val ≤ ζ ∨ 1-ζ ≤ v.2.val →
            B.bumpedReturnMovie l r k ε ζ v=B.returnMovie l r v) ∧
          ∀ v : Time × Time, B.sourceGraph v.2 ≠ B.bumpedReturnMovie l r k ε ζ v ∧
            ‖B.bumpedReturnMovie l r k ε ζ v‖ < 1 := by
  let k := p*(1-x)/((p-1)*(p-x))
  have kn : k ≠ 0 := div_ne_zero (mul_ne_zero p0 (sub_ne_zero.mpr hx.2.ne'))
    (mul_ne_zero (sub_ne_zero.mpr p1) (sub_ne_zero.mpr px))
  let ζ := min B.center.val (1-B.center.val)/2
  have ζpos : 0 < ζ := half_pos (lt_min B.center_interior.1 (by linarith [B.center_interior.2]))
  have ζleft : ζ < B.center.val := by
    have h := min_le_left B.center.val (1-B.center.val)
    dsimp [ζ]
    linarith [B.center_interior.1]
  have ζright : B.center.val < 1-ζ := by
    have h := min_le_right B.center.val (1-B.center.val)
    dsimp [ζ]
    linarith [B.center_interior.2]
  have ζsmall : ζ < 1/2 := by linarith
  have good := (B.return_exact anchor terminal).and
    ((B.return_uniform_small anchor terminal (by norm_num : (0:ℝ) < 1/4)).and
      (eventually_nhdsWithin_iff.mp event))
  obtain ⟨δ,δpos,nearby⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨ζ,ζpos,ζsmall,ζleft,ζright,δ,δpos,?_⟩
  intro l hl r hr ε εpos amplitude
  let physicalTime (u : Time) := (1-u.val)*l+u.val*r
  have timeNear (u : Time) : physicalTime u ∈ ball t δ := by
    have bounds : l ≤ physicalTime u ∧ physicalTime u ≤ r := by
      dsimp [physicalTime]
      constructor <;> nlinarith [u.property.1,u.property.2,hl.2,hr.1]
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [bounds.1,bounds.2,hl.1,hr.2]
  have valid (u : Time) := nearby (timeNear u)
  have rawSmall (v : Time × Time) : ‖B.returnMovie l r v‖ < 1/4 :=
    (valid v.1).2.1 v.2
  refine ⟨fun v => ⟨((valid v.1).1 v.2).1,((valid v.1).1 v.2).2.1⟩,
    B.bumped_boundary l r k ε ζpos.le,fun v => B.bumped_collar l r k ε ζ v,?_⟩
  intro v
  constructor
  · intro collision
    have projected : (B.returnMovie l r v-B.sourceGraph v.2).re=0 := by
      have eq := congrArg Complex.re collision
      simp only [LateralGraphBox.bumpedReturnMovie,ContinuousMap.coe_mk,
        Complex.add_re,Complex.smul_re,Complex.I_re,smul_eq_mul,mul_zero,add_zero] at eq
      exact sub_eq_zero.mpr eq.symm
    have vertical := congrArg Complex.im collision
    simp only [LateralGraphBox.bumpedReturnMovie,ContinuousMap.coe_mk,
      Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one] at vertical
    change (B.sourceGraph v.2).im=(B.returnMovie l r v).im+
      k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val at vertical
    have timeNonneg : 0 ≤ v.1.val*(1-v.1.val) :=
      mul_nonneg v.1.property.1 (sub_nonneg.mpr v.1.property.2)
    have bumpNonneg : 0 ≤ k*(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) := by
      have h := mul_nonneg (mul_nonneg (sq_nonneg k) εpos.le)
        (mul_nonneg timeNonneg (returnTent_nonneg ζ v.2.val))
      nlinarith [h]
    by_cases atWall : physicalTime v.1=t
    · have rawZero : B.returnMovie l r v=0 := by
        change B.returnGraph (physicalTime v.1,v.2)=0
        rw [atWall]
        exact B.return_at_contact terminal v.2
      have sourceY : K.curve (B.source v.2) 1=0 := by
        rw [rawZero] at projected
        simpa [LateralGraphBox.sourceGraph] using! projected
      have sourceEq : (B.source v.2).val=i :=
        by_contra fun h => B.transverse v.2 h sourceY
      have atCenter : v.2=B.center := B.source.injective (Subtype.ext (sourceEq.trans B.source_center.symm))
      have sourceZero : B.sourceGraph v.2=0 := by rw [atCenter]; exact B.source_center_zero site
      have θleft : 0 < v.1.val := by
        apply lt_of_le_of_ne v.1.property.1
        intro eq
        have wall := atWall
        dsimp [physicalTime] at wall
        rw [←eq] at wall
        norm_num at wall
        linarith [hl.2]
      have θright : v.1.val < 1 := by
        apply lt_of_le_of_ne v.1.property.2
        intro eq
        have wall := atWall
        dsimp [physicalTime] at wall
        rw [eq] at wall
        norm_num at wall
        linarith [hr.1]
      have tentPos : 0 < returnTent ζ v.2.val := by
        rw [atCenter]
        exact returnTent_pos ζleft ζright
      have bumpPos : 0 < k*(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) := by
        have h := mul_pos (mul_pos (sq_pos_of_ne_zero kn) εpos)
          (mul_pos (mul_pos θleft (sub_pos.mpr θright)) tentPos)
        nlinarith [h]
      rw [sourceZero,rawZero] at vertical
      simp only [Complex.zero_im] at vertical
      have zeroB : k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val=0 := by
        linarith only [vertical]
      rw [zeroB,mul_zero] at bumpPos
      exact lt_irrefl _ bumpPos
    · have strict := ((valid v.1).2.2 atWall).2 v.2 projected
      change 0 < k*(B.returnMovie l r v-B.sourceGraph v.2).im at strict
      rw [Complex.sub_im] at strict
      rw [vertical] at strict
      have negative : 0 < -(k*(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val)) := by
        convert! strict using 1 <;> ring
      linarith only [negative,bumpNonneg]
  · have bumpBound := LateralGraphBox.bump_norm_le k ε ζpos.le v
    change ‖B.returnMovie l r v+
      (k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) • Complex.I‖ < 1
    exact (norm_add_le _ _).trans_lt (by linarith [rawSmall v,bumpBound])

end
end Trefoil.Cone
