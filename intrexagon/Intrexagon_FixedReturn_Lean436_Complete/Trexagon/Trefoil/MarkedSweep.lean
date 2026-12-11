import TrexagonCompat
import Trefoil.ExactMarkedSmoothing

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section

structure MarkedSweepStep {K : AnalyticKnot} (E : Event K) (t ρ x y : ℝ) where
  site : ℝ
  passage : IsolatedPassage E site t x y
  fan : Slide.SourceFan K E.a passage.center
  chart : MarkedCrossingChart (passage.window fan)
  active : chart.i = site
  plane : GoodCut K
  cut : PrivateCut K E.a (E.D.cut site).1 (E.D.cut site).2 passage.center plane
  realizes : ∀ᶠ s in 𝓝 passage.center, chart.AccessibleSlice s ∅ →
    let p : Marks := ((E.a,(E.D.cut site).1),((E.D.cut site).2,passage.center))
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ z, H 0 z=z) ∧
      H 1 '' closedArc K p.1.1 p.1.2 = range (chart.smoothingCircle s false) ∧
      H 1 '' closedArc K p.2.1 p.2.2 = range (chart.smoothingCircle s true) ∧
      (∀ e (u : Time), H 1 (privateSidePoint K p e ((2-u.val)/4))=chart.endCap s (face e) u) ∧
      ∀ j∈E.D.sites.erase site, FourSpectatorMarks chart s j ρ p (H 1)

theorem marked_steps_of_exact_sweep (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    {a t : ℝ} (span : t<a+1) (R : ContactRuling K a t) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ δ>0, ∀ (i : ℝ) (E : Event K), LocalizedLoss K a t i δ E →
      ExactPrivateCuts E.D →
      AmbientIsotopic (shortcut K a E.L) (E.D.family E.L) ∧
      AmbientIsotopic (shortcut K a E.R) (E.D.family E.R) ∧
      Relation.TransGen (fun x y => Nonempty (MarkedSweepStep E t ρ x y)) E.L E.R := by
  filter_upwards [accessible_smoothing_realized_by_exact_source_cut K knotted span] with ρ data
  obtain ⟨δ,dp,realize⟩ := data
  refine ⟨δ,dp,?_⟩
  intro i E loc cuts
  obtain ⟨left,right,chain⟩ := resolved_sweep_passages loc R.fans
  refine ⟨left,right,Relation.TransGen.mono ?_ _ _ chain⟩
  rintro x y ⟨j,⟨P⟩⟩
  have bounds := P.inSweep (Ioo_subset_Icc_self P.interior)
  have turn : P.center ∈ Ioo E.a (E.a+1) :=
    ⟨E.times.1.trans_le bounds.1,bounds.2.trans_lt E.times.2.2.2.2.2⟩
  have fans : ∀ z∈Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a z) :=
    (show E.a=a from loc.anchor) ▸ R.fans
  obtain ⟨F⟩ := fans _ turn
  let W := P.window F
  obtain ⟨C,G,cut,near⟩ := realize j W (P.localized_window F loc) cuts F
  have active : C.i=j := by
    let v := C.central_attachment_fractions.1
    have pos (k : ℝ) (hk : k∈({C.v,C.w,1-C.v,1-C.w} : Set ℝ)) : 0<k :=
      (div_pos_iff_of_pos_left C.positive).mp (v k hk).1
    have hit : P.center ∈ secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
      ⟨bounds,C.v,⟨pos _ (by simp),by linarith [pos (1-C.v) (by simp)]⟩,
        C.w,⟨pos _ (by simp),by linarith [pos (1-C.w) (by simp)]⟩,C.crossing⟩
    exact Classical.byContradiction (fun ne => Set.disjoint_left.mp
      (E.D.separateTimes C.site P.active ne) hit P.secant)
  refine ⟨⟨j,P,F,C,active,G,?_,?_⟩⟩
  · simpa only [←active] using! cut
  · simpa only [←active] using! near

theorem classified_marked_sweeps (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬HasTrefoilHexagon K) :
    ∃ a t i : ℝ, a∈Ico (0:ℝ) 1 ∧ Exposed K a ∧ contact K a t ∧
      i∈physicalSites K a t ∧ Nonempty (ContactCase K a t i) ∧ (∃ j∈physicalSites K a t, j≠i) ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E ∧
        ExactPrivateCuts E.D ∧ AmbientIsotopic (shortcut K a E.L) (E.D.family E.L) ∧
        AmbientIsotopic (shortcut K a E.R) (E.D.family E.R) ∧
        Relation.TransGen (fun x y => Nonempty (MarkedSweepStep E t ρ x y)) E.L E.R := by
  obtain ⟨a,t,i,ha,ex,_,ct,site,cases,other,all⟩ := classified_multiple_loss_with_exact_cuts K knotted noHex
  obtain ⟨E₀,loc₀,_⟩ := all 1 one_pos
  have span : t<a+1 := by rw [←loc₀.anchor]; exact loc₀.bracket.2.2.1.trans E₀.times.2.2.2.2.2
  obtain ⟨C⟩ := cases
  have R : ContactRuling K a t := by
    cases C with
    | single r _ | nondevelopable r _ _ _ | developableWithoutMovingFocus r _ _ _ | developableWithMovingFocus r _ _ _ => exact r
  refine ⟨a,t,i,ha,ex,ct,site,⟨C⟩,other,?_⟩
  filter_upwards [marked_steps_of_exact_sweep K knotted span R] with ρ data
  obtain ⟨δ,dp,step⟩ := data
  intro ε ep
  obtain ⟨E,loc,cuts⟩ := all (min δ ε) (lt_min dp ep)
  exact ⟨E,loc.mono (min_le_right ..),cuts,step i E (loc.mono (min_le_left ..)) cuts⟩

theorem MarkedSweepStep.split {K : AnalyticKnot} {E : Event K} {t ρ x y : ℝ}
    (step : MarkedSweepStep E t ρ x y) (noHex : ¬HasTrefoilHexagon K) :
    ∀ᶠ s in 𝓝 step.passage.center, step.chart.AccessibleSlice s ∅ →
      SphereSeparated (range (step.chart.smoothingCircle s false)) (range (step.chart.smoothingCircle s true)) := by
  obtain ⟨W,r,rp,inside,outside⟩ := private_loops_split_of_no_trexagon step.cut noHex
  filter_upwards [step.realizes] with s moves
  intro access
  obtain ⟨H,_,_,_,left,right,_,_⟩ := moves access
  refine ⟨(H 1).symm.trans W,r,rp,?_,?_⟩
  · rw [←left]
    rintro _ ⟨u,hu,rfl⟩
    simpa using! inside hu
  · rw [←right]
    rintro _ ⟨u,hu,rfl⟩
    simpa using! outside hu

end
end Trefoil.OneHole.Extraction
