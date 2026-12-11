import TrexagonCompat
import RegularBoundaryRepair

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

def sourceMovie (B : LateralGraphBox K i) : C(Time × Time,ℂ) :=
  B.sourceGraph.comp ⟨Prod.snd,continuous_snd⟩

def returnMovie (B : LateralGraphBox K i) (l r : ℝ) : C(Time × Time,ℂ) :=
  B.returnGraph.comp ⟨fun v => ((1-v.1.val)*l+v.1.val*r,v.2),by fun_prop⟩

theorem source_ends_re_nonzero (B : LateralGraphBox K i) :
    (B.sourceGraph 0).re ≠ 0 ∧ (B.sourceGraph 1).re ≠ 0 :=
  ⟨B.transverse 0 (by rw [B.source_start]; exact B.before.ne),
    B.transverse 1 (by rw [B.source_stop]; exact B.after.ne')⟩

theorem return_uniform_small {a t p ε : ℝ} (B : LateralGraphBox K i)
    (anchor : K.curve a=0) (terminal : LateralHit K t 1 p) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ z : Time, ‖B.returnGraph (s,z)‖ < ε := by
  have at0 := terminal.germ.self_of_nhds
  have y0 : K.curve t 1=0 := by simpa using! at0.1
  have z0 : K.curve t 2=0 := by simpa using! at0.2
  have normalc : ContinuousAt (fun s => ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖) t := by
    apply ContinuousAt.norm
    change ContinuousAt (Complex.equivRealProdCLM.symm ∘
      (fun s => (K.curve s 1,K.curve s 2))) t
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((K.coordAt 1 t).continuousAt.prodMk (K.coordAt 2 t).continuousAt)
  have small : ∀ᶠ s in 𝓝 t, ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < ε :=
    normalc.eventually_lt_const (by dsimp only; rw [y0,z0]; change ‖(0:ℂ)‖ < ε; simpa)
  filter_upwards [B.return_exact anchor terminal,small] with s actual small
  intro z
  change ‖B.returnFraction (s,z) • (⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < ε
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (actual z).1.1]
  exact (mul_le_mul_of_nonneg_right (actual z).1.2.le (norm_nonneg _)).trans_lt
    (by simpa using! small)

end LateralGraphBox

theorem regular_actual_contact_movie {K : AnalyticKnot} {a t i x p η : ℝ}
    (anchor : K.curve a=0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x)
    (hx : x ∈ Ioo (0:ℝ) 1) (hη : 0 < η)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    ∃ B : LateralGraphBox K i, i-η < B.l ∧ B.r < i+η ∧
      ∃ δ > (0:ℝ), ∀ l ∈ Ioo (t-δ) t, ∀ r ∈ Ioo t (t+δ),
        (∀ v : Time × Time,
          B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2) ∈ Ioo (0:ℝ) 1 ∧
          B.chart (edge (K.curve a) (K.curve ((1-v.1.val)*l+v.1.val*r))
            (B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)))=
              (v.2.val,B.returnMovie l r v)) ∧
        ∃ Q : C(Time × Time,ℂ), Set.EqOn Q (B.returnMovie l r) Tangle.boxBoundary ∧
          (∀ v, B.sourceGraph v.2 ≠ Q v ∧ ‖Q v‖ < 1) ∧
          ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
            (∀ v, (H v).1=v.1) ∧ (∀ z w, H ((0,z),w)=((0,z),w)) ∧
            (∀ u z, H ((u,z),B.sourceGraph z)=((u,z),B.sourceGraph z) ∧
              H ((u,z),B.returnGraph (l,z))=((u,z),Q (u,z))) ∧
            (∀ v w, 1 ≤ ‖w‖ → H (v,w)=(v,w)) ∧
            (∀ u z, z=0 ∨ z=1 →
              H ((u,z),B.returnGraph (l,z))=
                ((u,z),B.returnGraph ((1-u.val)*l+u.val*r,z))) := by
  let k := p*(1-x)/((p-1)*(p-x))
  have kn : k ≠ 0 := div_ne_zero (mul_ne_zero p0 (sub_ne_zero.mpr hx.2.ne'))
    (mul_ne_zero (sub_ne_zero.mpr p1) (sub_ne_zero.mpr px))
  obtain ⟨B,cl,cr,event⟩ := regular_actual_graph_side anchor p0 p1 px hx hη terminal site
  let m := min |(B.sourceGraph 0).re| |(B.sourceGraph 1).re|
  have mp : 0 < m := lt_min (abs_pos.mpr B.source_ends_re_nonzero.1)
    (abs_pos.mpr B.source_ends_re_nonzero.2)
  have good := (B.return_exact anchor terminal).and
    ((B.return_uniform_small anchor terminal mp).and (eventually_nhdsWithin_iff.mp event))
  obtain ⟨δ,hδ,nearby⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨B,cl,cr,δ,hδ,?_⟩
  intro l hl r hr
  let physicalTime (u : Time) := (1-u.val)*l+u.val*r
  have timeNear (u : Time) : physicalTime u ∈ ball t δ := by
    have bounds : l ≤ physicalTime u ∧ physicalTime u ≤ r := by
      dsimp [physicalTime]
      constructor <;> nlinarith [u.property.1,u.property.2,hl.2,hr.1]
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [bounds.1,bounds.2,hl.1,hr.2]
  have valid (u : Time) := nearby (timeNear u)
  have actual (v : Time × Time) := (valid v.1).1 v.2
  have small (v : Time × Time) : ‖B.returnMovie l r v‖ < m := (valid v.1).2.1 v.2
  have side (u : Time) (ne : physicalTime u ≠ t) (z : Time) :
      (B.returnGraph (physicalTime u,z)-B.sourceGraph z).re=0 →
        0 < k*(B.returnGraph (physicalTime u,z)-B.sourceGraph z).im :=
    ((valid u).2.2 ne).2 z
  have boundarySlit (v : Time × Time) (hv : v ∈ Tangle.boxBoundary) :
      (⟨0,-k⟩ : ℂ)*(B.returnMovie l r v-B.sourceMovie v) ∈ Complex.slitPlane := by
    rcases hv with left|right|bottom|top
    · change v.1=0 at left
      apply rotated_normal_mem_slitPlane kn
      exact side v.1 (by simp [physicalTime,left]; exact hl.2.ne) v.2
    · change v.1=1 at right
      apply rotated_normal_mem_slitPlane kn
      exact side v.1 (by simp [physicalTime,right]; exact hr.1.ne') v.2
    all_goals
      apply rotated_normal_mem_slitPlane kn
      intro zero
      have eq : (B.returnMovie l r v).re=(B.sourceGraph v.2).re := by
        simpa only [Complex.sub_re,sub_eq_zero] using! zero
      have bound := Complex.abs_re_le_norm (B.returnMovie l r v)
      rw [eq] at bound
      have edgeBound : m ≤ |(B.sourceGraph v.2).re| := by
        first
        | change v.2=0 at bottom; rw [bottom]; exact min_le_left ..
        | change v.2=1 at top; rw [top]; exact min_le_right ..
      exact False.elim (by linarith [small v])
  obtain ⟨Q,trace,apart,H,level,start,moves,rim,_⟩ :=
    Tangle.slit_boundary_pair_motion (B.sourceMovie) (B.returnMovie l r)
      (fun v => B.normal_small v.2) (fun v _ => (actual v).2.2)
      (⟨0,-k⟩ : ℂ) (by intro eq; exact kn (by simpa using! congrArg Complex.im eq)) boundarySlit
  refine ⟨fun v => ⟨(actual v).1,(actual v).2.1⟩,Q,trace,apart,H,level,start,?_,rim,?_⟩
  · intro u z
    simpa [LateralGraphBox.sourceMovie,LateralGraphBox.returnMovie] using! moves u z
  · intro u z endpoint
    have boundary : (u,z) ∈ Tangle.boxBoundary := Or.inr (Or.inr endpoint)
    have h := (moves u z).2
    rw [trace boundary] at h
    simpa [LateralGraphBox.returnMovie] using! h

end
end Trefoil.Cone
