import TrexagonCompat
import MarkedChordSplitNeighborhood

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
noncomputable section

theorem moving_sphere_near_event {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (G : ℝ → Space ≃ₜ Space) (R : C(ℝ,ℝ))
    (joint : Continuous (fun p : ℝ × Space => G p.1 p.2))
    (first : MapsTo (G E.b) (C.componentTrace E.b false) (ball 0 (R E.b)))
    (second : MapsTo (G E.b) (C.componentTrace E.b true) (closedBall 0 (R E.b))ᶜ) :
    ∀ᶠ s in 𝓝 E.b,
      MapsTo (G s) (C.componentTrace s false) (ball 0 (R s)) ∧
      MapsTo (G s) (C.componentTrace s true) (closedBall 0 (R s))ᶜ ∧
      (s≠E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        C.componentTrace s false ∪ C.componentTrace s true) := by
  obtain ⟨d,dp,cont,trace⟩ := C.physical_smoothing_movie
  let X := Icc (E.b-d) (E.b+d)
  let b : X := ⟨E.b,by constructor <;> linarith⟩
  have value (e : Bool) : Continuous
      (fun q : X × AddCircle (3:ℝ) => ‖G q.1 (C.smoothingCircle q.1 e q.2)‖) :=
    (joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk (cont e))).norm
  have radius : Continuous (fun q : X × AddCircle (3:ℝ) => R q.1) :=
    R.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have early : ∀ᶠ s : X in 𝓝 b,∀ z : AddCircle (3:ℝ),
      ‖G s (C.smoothingCircle s false z)‖<R s := by
    have all : ∀ᶠ s : X in 𝓝 b,∀ z∈(univ : Set (AddCircle (3:ℝ))),
        ‖G s (C.smoothingCircle s false z)‖<R s := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z hz
      apply (value false).continuousAt.eventually_lt radius.continuousAt
      have member := first ((trace E.b b.property).1 false |>.2 ▸ mem_range_self z)
      simpa only [mem_ball,dist_zero_right] using! member
    simpa only [mem_univ,forall_const] using! all
  have late : ∀ᶠ s : X in 𝓝 b,∀ z : AddCircle (3:ℝ),
      R s<‖G s (C.smoothingCircle s true z)‖ := by
    have all : ∀ᶠ s : X in 𝓝 b,∀ z∈(univ : Set (AddCircle (3:ℝ))),
        R s<‖G s (C.smoothingCircle s true z)‖ := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z hz
      apply radius.continuousAt.eventually_lt (value true).continuousAt
      have member := second ((trace E.b b.property).1 true |>.2 ▸ mem_range_self z)
      simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using! member
    simpa only [mem_univ,forall_const] using! all
  obtain ⟨ε,ep,valid⟩ := Metric.mem_nhds_iff.mp (early.and late)
  filter_upwards [ball_mem_nhds E.b (lt_min dp ep)] with s hs
  have distSmall : dist s E.b<min d ε := hs
  have inI : s∈Icc (E.b-d) (E.b+d) := by
    have h := distSmall.trans_le (min_le_left ..)
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have close : (⟨s,inI⟩ : X)∈ball b ε := distSmall.trans_le (min_le_right ..)
  obtain ⟨earlyAt,lateAt⟩ := valid close
  obtain ⟨slice,_,surgery⟩ := trace s inI
  rw [←(slice false).2,←(slice true).2]
  refine ⟨?_,?_,surgery⟩
  · rintro _ ⟨z,rfl⟩
    simpa only [mem_ball,dist_zero_right] using! earlyAt z
  · rintro _ ⟨z,rfl⟩
    simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using! lateAt z

end
end Trefoil.Tangle.MarkedCrossingChart
