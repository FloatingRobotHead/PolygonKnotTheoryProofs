import TrexagonCompat
import RegularActualGraphBox
import Trefoil.TangleWinding

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology

noncomputable section

theorem regular_actual_graph_side {K : AnalyticKnot} {a t i x p η : ℝ}
    (anchor : K.curve a=0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x)
    (hx : x ∈ Ioo (0:ℝ) 1) (hη : 0 < η)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∃ B : LateralGraphBox K i, i-η < B.l ∧ B.r < i+η ∧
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
  obtain ⟨B,cl,cr⟩ := site.actual_graph_box hx (lt_min hη hδ)
  have closeL : i-η < B.l := by linarith [min_le_left η δ]
  have closeR : B.r < i+η := by linarith [min_le_left η δ]
  have shift : Tendsto (fun s : ℝ => s-t) (𝓝[≠] t) (𝓝[≠] 0) := by
    simpa using! ((hasDerivAt_id t).sub_const t).tendsto_nhdsNE (by norm_num : (1:ℝ) ≠ 0)
  refine ⟨B,closeL,closeR,?_⟩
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
      constructor <;> linarith [hj.1,hj.2,min_le_right η δ]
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

theorem rotated_normal_mem_slitPlane {k : ℝ} (kn : k ≠ 0) (d : ℂ)
    (side : d.re=0 → 0 < k*d.im) : (⟨0,-k⟩ : ℂ)*d ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases zero : d.re=0
  · left
    change 0 < 0*d.re-(-k)*d.im
    nlinarith [side zero]
  · right
    change 0*d.im+(-k)*d.re ≠ 0
    simpa using! mul_ne_zero (neg_ne_zero.mpr kn) zero

theorem regular_actual_graph_slit {K : AnalyticKnot} {a t i x p η : ℝ}
    (anchor : K.curve a=0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x)
    (hx : x ∈ Ioo (0:ℝ) 1) (hη : 0 < η)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∃ B : LateralGraphBox K i, i-η < B.l ∧ B.r < i+η ∧
      ∀ᶠ s in 𝓝[≠] t,
        (∀ z : Time, B.returnFraction (s,z) ∈ Ioo (0:ℝ) 1 ∧
          B.chart (edge (K.curve a) (K.curve s) (B.returnFraction (s,z)))=
            (z.val,B.returnGraph (s,z)) ∧ ‖B.returnGraph (s,z)‖ < 1) ∧
        ∀ z : Time, (⟨0,-k⟩ : ℂ)*(B.returnGraph (s,z)-B.sourceGraph z)
          ∈ Complex.slitPlane := by
  let k := p*(1-x)/((p-1)*(p-x))
  have kn : k ≠ 0 := div_ne_zero (mul_ne_zero p0 (sub_ne_zero.mpr hx.2.ne'))
    (mul_ne_zero (sub_ne_zero.mpr p1) (sub_ne_zero.mpr px))
  obtain ⟨B,cl,cr,event⟩ := regular_actual_graph_side anchor p0 p1 px hx hη terminal site
  refine ⟨B,cl,cr,?_⟩
  filter_upwards [event] with s h
  exact ⟨h.1,fun z => rotated_normal_mem_slitPlane kn _ (h.2 z)⟩

end
end Trefoil.Cone

namespace Trefoil.Tangle
open Set
open scoped Topology
noncomputable section

theorem same_slit_plane_relative (p q P Q : C(Time,ℂ)) (ends : Set Time)
    (rotation : ℂ) (rotation_ne : rotation ≠ 0)
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖) < 1)
    (onEnds : ∀ z ∈ ends, p z=P z ∧ q z=Q z)
    (source_slit : ∀ z, rotation*(q z-p z) ∈ Complex.slitPlane)
    (target_slit : ∀ z, rotation*(Q z-P z) ∈ Complex.slitPlane) :
    Relative p q P Q ends := by
  have source_ne (z) : q z-p z ≠ 0 := by
    intro h
    exact Complex.slitPlane_ne_zero (source_slit z) (by rw [h,mul_zero])
  have target_ne (z) : Q z-P z ≠ 0 := by
    intro h
    exact Complex.slitPlane_ne_zero (target_slit z) (by rw [h,mul_zero])
  let sourceLog : C(Time,ℂ) := ⟨fun z => Complex.log (rotation*(q z-p z)),
    (continuous_const.mul (q.continuous.sub p.continuous)).clog source_slit⟩
  let targetLog : C(Time,ℂ) := ⟨fun z => Complex.log (rotation*(Q z-P z)),
    (continuous_const.mul (Q.continuous.sub P.continuous)).clog target_slit⟩
  apply (relative_iff_log p q P Q ends inside
    (fun z => sub_ne_zero.mp (source_ne z)) onEnds).mpr
  refine ⟨targetLog-sourceLog,?_,?_⟩
  · intro z
    change Complex.exp (Complex.log (rotation*(Q z-P z))-
      Complex.log (rotation*(q z-p z)))*(q z-p z)=Q z-P z
    rw [Complex.exp_sub,Complex.exp_log (mul_ne_zero rotation_ne (target_ne z)),
      Complex.exp_log (mul_ne_zero rotation_ne (source_ne z))]
    field_simp [rotation_ne,source_ne z] <;> ring
  · intro z hz
    change Complex.log (rotation*(Q z-P z))-Complex.log (rotation*(q z-p z))=0
    rw [←(onEnds z hz).1,←(onEnds z hz).2,sub_self]

end
end Trefoil.Tangle
