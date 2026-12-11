import TrexagonCompat
import MarkedChordBandTrace
import AlternateWallCircleFamily

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Topology Metric
open scoped Topology
noncomputable section

theorem physical_smoothing_movie {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∃ δ>0,
      (∀ e : Bool, Continuous (fun p : Icc (E.b-δ) (E.b+δ) × AddCircle (3:ℝ) =>
        C.smoothingCircle p.1 e p.2)) ∧
      ∀ s∈Icc (E.b-δ) (E.b+δ),
        (∀ e, IsEmbedding (C.smoothingCircle s e) ∧
          range (C.smoothingCircle s e)=C.componentTrace s e) ∧
        Disjoint (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) ∧
        (s≠E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) := by
  have surgery := eventually_nhdsWithin_iff.mp C.smoothingCircles_bandSurgery
  have near := C.smoothingLeg_continuous.and (C.smoothingLeg_glue.and (C.smoothingCircles_trace.and surgery))
  obtain ⟨d,dp,ok⟩ := Metric.mem_nhds_iff.mp near
  let δ := d/2
  have inside {s} (hs : s∈Icc (E.b-δ) (E.b+δ)) : s∈ball E.b d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [δ] at hs; constructor <;> linarith [hs.1,hs.2]
  refine ⟨δ,half_pos dp,?_,?_⟩
  · intro e
    let X := Icc (E.b-δ) (E.b+δ)
    have legs (j : Fin 3) : Continuous (fun p : X × Time => C.smoothingLeg p.1 e j p.2) := by
      apply continuous_iff_continuousAt.mpr; intro p
      let incl (x : X × Time) : ℝ × Time := (x.1.val,x.2)
      have inner : Continuous incl := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      have outer : ContinuousAt (fun y : ℝ × Time => C.smoothingLeg y.1 e j y.2) (incl p) :=
        (ok (inside p.1.property)).1 e j p.2
      change ContinuousAt ((fun y : ℝ × Time => C.smoothingLeg y.1 e j y.2) ∘ incl) p
      exact outer.comp inner.continuousAt
    exact triangleCircle_continuous_family
      (fun (s : X) => C.smoothingLeg s e 0) (fun (s : X) => C.smoothingLeg s e 1)
      (fun (s : X) => C.smoothingLeg s e 2) (legs 0) (legs 1) (legs 2)
      (fun s => (ok (inside s.property)).2.1 e 0) (fun s => (ok (inside s.property)).2.1 e 1)
      (fun s => (ok (inside s.property)).2.1 e 2)
  · intro s hs
    obtain ⟨_,_,tr,sur⟩ := ok (inside hs)
    exact ⟨tr.1,tr.2,sur⟩

end
end Trefoil.Tangle.MarkedCrossingChart
