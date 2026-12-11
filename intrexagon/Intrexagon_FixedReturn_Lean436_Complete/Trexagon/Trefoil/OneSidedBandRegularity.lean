import Mathlib.Analysis.Calculus.MeanValue
import TrexagonCompat
import Trefoil.SectionBProgress
import Trefoil.RegularizeSpanningSphere

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace
noncomputable section

private theorem right_analytic_derivative {f g : ℝ → ℝ} {c : ℝ} (ag : AnalyticAt ℝ g c)
    (atc : f c=g c) (agreement : f =ᶠ[𝓝[>] c] g) (isolated : ∀ᶠ z in 𝓝[>] c, f z≠f c) :
    ∀ᶠ z in 𝓝[>] c, deriv f z≠0 := by
  have nonflat : ¬(∀ᶠ z in 𝓝 c, deriv g z=0) := by
    intro flat
    obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp (ag.eventually_analyticAt.and flat)
    have constant : ∀ᶠ z in 𝓝 c, g z=g c := by
      filter_upwards [ball_mem_nhds c dp] with z hz
      exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c d).isPreconnected
        (fun x hx => (near hx).1.differentiableAt.differentiableWithinAt)
        (fun x hx => (near hx).2) hz (mem_ball_self dp)
    obtain ⟨z,ne,eq,co⟩ := (isolated.and (agreement.and (constant.filter_mono nhdsWithin_le_nhds))).exists
    exact ne ((eq.trans co).trans atc.symm)
  have reg := (ag.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left nonflat).filter_mono
    (nhdsWithin_mono c (show Ioi c⊆{c}ᶜ from fun _ h => ne_of_gt h))
  obtain ⟨ε,ep,eq⟩ := Metric.mem_nhdsWithin_iff.mp agreement
  have near : ∀ᶠ z in 𝓝[>] c, z∈ball c ε ∩ Ioi c :=
    (show ∀ᶠ z in 𝓝[>] c, z∈ball c ε from nhdsWithin_le_nhds (ball_mem_nhds c ep)).and self_mem_nhdsWithin
  filter_upwards [reg,near] with z hz zIn
  have localEq : f =ᶠ[𝓝 z] g := mem_of_superset ((isOpen_ball.inter isOpen_Ioi).mem_nhds zIn) eq
  rw [localEq.deriv_eq]
  exact hz

noncomputable def AffineRight (D : (ℝ × ℂ) ≃ₜ Space) (W : Space ≃ₜ Space) (c : ℝ) : Prop :=
  ∃ (A : (ℝ × ℂ) →L[ℝ] Space) (v : Space), W (D (c,0))=A (c,0)+v ∧
    ∀ᶠ z in 𝓝[>] c, (fun p => W (D p)) =ᶠ[𝓝 (z,(0:ℂ))] (fun p => A p+v)

theorem AffineRight.regular {D : (ℝ × ℂ) ≃ₜ Space} {W : Space ≃ₜ Space} {c : ℝ}
    (sector : AffineRight D W c) (pos : 0<‖W (D (c,0))‖)
    (isolated : ∀ᶠ z in 𝓝[>] c, ‖W (D (z,0))‖≠‖W (D (c,0))‖) :
    (∀ᶠ z in 𝓝[>] c, deriv (fun t : ℝ => ‖W (D (t,0))‖) z≠0) ∧
    ∃ᶠ z in 𝓝[>] c, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ, HasStrictFDerivAt (fun p => ‖W (D p)‖) L (z,0) := by
  obtain ⟨A,v,atc,near⟩ := sector
  let f (z : ℝ) := ‖W (D (z,0))‖
  let w := A (1,0)
  let g (z : ℝ) := (z^2)*‖w‖^2 + 2*z*⟪w,v⟫ + ‖v‖^2
  have a (z : ℝ) : A (z,0)=z • w := by
    change A (z,0)=z • A (1,0)
    rw [←map_smul]; simp
  have quad (z : ℝ) : ‖A (z,0)+v‖^2=g z := by
    rw [a,norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,mul_pow,sq_abs]
    dsimp [g]; ring
  have ag : AnalyticAt ℝ g c := by dsimp [g]; fun_prop
  have m : (fun z => (f z)^2) =ᶠ[𝓝[>] c] g := near.mono fun z eq => by
    change ‖W (D (z,0))‖^2=_
    rw [show W (D (z,0))=A (z,0)+v from eq.self_of_nhds,quad]
  have qiso : ∀ᶠ z in 𝓝[>] c, (f z)^2≠(f c)^2 := isolated.mono fun z h same => by
    apply h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 same
  have ds := right_analytic_derivative ag
    (show (f c)^2=g c by change ‖W (D (c,0))‖^2=_; rw [atc,quad]) m qiso
  have cf : Continuous f := (D.trans W).continuous.norm.comp (continuous_id.prodMk continuous_const)
  have positive : ∀ᶠ z in 𝓝[>] c, 0<f z := (cf.continuousAt.eventually_const_lt pos).filter_mono nhdsWithin_le_nhds
  have smooth : ∀ᶠ z in 𝓝[>] c, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ, HasStrictFDerivAt (fun p => ‖W (D p)‖) L (z,0) := by
    filter_upwards [near,positive] with z eq hz
    have here : W (D (z,0))=A (z,0)+v := eq.self_of_nhds
    have nz : A (z,0)+v≠0 := by rw [←here]; exact norm_pos_iff.mp hz
    have cam : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => A p+v) (z,0) := A.contDiff.contDiffAt.add contDiffAt_const
    have sm : ContDiffAt ℝ 1 (fun p => ‖A p+v‖) (z,0) :=
      (contDiffAt_norm ℝ (n:=1) nz).comp (z,0) cam
    exact ⟨_,sm.hasStrictFDerivAt_fderiv (by norm_num) |>.congr_of_eventuallyEq (eq.mono (fun _ h => congrArg norm h.symm))⟩
  refine ⟨?_,smooth.frequently⟩
  filter_upwards [smooth,ds] with z derivAt notZero
  obtain ⟨L,full⟩ := derivAt
  have along : HasDerivAt (fun t : ℝ => (t,(0:ℂ))) (1,0) z := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have chain := full.hasFDerivAt.comp_hasDerivAt z along
  have hd : DifferentiableAt ℝ f z := chain.differentiableAt
  have dd := (hd.hasDerivAt.pow 2).deriv
  intro zero
  change deriv f z=0 at zero
  exact notZero (by change deriv (f^2) z=0; rw [dd,zero,mul_zero])

end
end Trefoil.Tangle.BandTrim

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Tangle.BandTrim
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem physical_sphere_of_one_sided_span {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (e : Bool) (W : Space ≃ₜ Space) (r : ℝ),
      (∀ b, range (C.smoothingCircle s b)⊆side W r e b) →
      ∀ P : Span (C.box s ∘ chordBand (C.height s)) W r,
      AffineRight (C.box s) W (P.arc 0).1.val → ∀ V∈𝓝 r,
      ∃ Q : TransverseBandSphere (C.box s) (C.height s) (E.D.family s), Q.radius∈V ∧
        EqOn Q.chart W (range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) ∧
        (∀ x∈range (C.smoothingCircle s e), ‖Q.chart x‖<Q.radius) ∧
        (∀ x∈range (C.smoothingCircle s (!e)), Q.radius<‖Q.chart x‖) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.common_oriented_surgery,C.smoothingCircles_bandSurgery,C.local_tangle,
    (small.and (C.original_exterior_near.and C.smoothingCircles_trace)).filter_mono nhdsWithin_le_nhds]
    with s common surgery model data
  intro e W r sides P sector V window
  let D := C.box s
  let k := C.height s
  let c := (P.arc 0).1
  let f (t : ℝ) := ‖W (D (t,0))‖
  have nk := nonzero_of_model model
  have tip (b : Bool) : D ((MarkedCrossingChart.face b).val,0)∈range (C.smoothingCircle s b) := by
    simpa [D,chordBand] using! ((common k data.1).2.2 b (MarkedCrossingChart.face b,0)).2 rfl
  have inner (x : Space) (hx : x∈range (C.smoothingCircle s e)) : ‖W x‖<r := by
    simpa only [side,if_true,mem_preimage,mem_ball_zero_iff] using! sides e hx
  have outer (x : Space) (hx : x∈range (C.smoothingCircle s (!e))) : r<‖W x‖ := by
    have ne : (!e)≠e := by cases e <;> decide
    simpa only [side,if_neg ne,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using! sides (!e) hx
  have rp := (norm_nonneg _).trans_lt (inner _ (tip e))
  have hit (z : Time) : f z.val=r ↔ z=c := by
    simpa [f,D,c,boundaryRail,chordBand,mem_sphere_zero_iff_norm] using! P.to_physical.rail_hits nk z false
  have root := (hit c).2 rfl
  have last : f 1≠r := by
    cases e
    · exact (inner _ (tip false)).ne
    · exact (outer _ (tip false)).ne'
  have hc : c.val<1 := lt_of_le_of_ne c.property.2 (fun h => last (h ▸ root))
  have iso : ∀ᶠ z in 𝓝[>] c.val, f z≠f c.val := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds] with z more below
    intro eq
    have h : z=c.val := congrArg Subtype.val ((hit ⟨z,c.property.1.trans (le_of_lt more),below.le⟩).1 (eq.trans root))
    exact (ne_of_gt more) h
  obtain ⟨reg,accessible⟩ := sector.regular (show 0<f c.val from root ▸ rp) iso
  apply regularize_spanning_at_accessible_levels D (cylinderExterior D (E.D.family s)) (fun _ h => h.2) nk
    data.1 data.2.1.2.1 surgery (fun b => isCompact_range (data.2.2.1 b).1.continuous)
    tip W inner outer P.to_physical _ accessible window
  dsimp only
  exact fun hc hr order only => unique_levels_of_regular_right_germ
    ((D.trans W).continuous.norm.comp (continuous_id.prodMk continuous_const)) hc hr reg order only

end
end Trefoil.OneHole.Extraction.ProofBlocks
