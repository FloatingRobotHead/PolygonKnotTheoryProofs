import TrexagonCompat
import MarkedChordFamily

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Topology Metric
open scoped Topology
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

theorem moving_sphere_on_components {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)
    (H : ℝ → Space ≃ₜ Space) (contH : Continuous (fun p : ℝ × Space => H p.1 p.2)) (r : ℝ) (label : Bool)
    (first : MapsTo (H E.b) (C.componentTrace E.b label) (ball 0 r))
    (second : MapsTo (H E.b) (C.componentTrace E.b (!label)) (closedBall 0 r)ᶜ) :
    ∀ᶠ s in 𝓝 E.b, MapsTo (H s) (C.componentTrace s label) (ball 0 r) ∧
      MapsTo (H s) (C.componentTrace s (!label)) (closedBall 0 r)ᶜ ∧
      (s≠E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        C.componentTrace s false ∪ C.componentTrace s true) := by
  obtain ⟨d,dp,cont,trace⟩ := C.physical_smoothing_movie
  let X := Icc (E.b-d) (E.b+d)
  let b : X := ⟨E.b,by constructor <;> linarith⟩
  have keep (e : Bool) (U : Set Space) (op : IsOpen U) (atb : MapsTo (H E.b) (C.componentTrace E.b e) U) :
      ∀ᶠ s : X in 𝓝 b, ∀ z : AddCircle (3:ℝ), H s (C.smoothingCircle s e z) ∈ U := by
    have c : Continuous (fun q : X × AddCircle (3:ℝ) => H q.1 (C.smoothingCircle q.1 e q.2)) :=
      contH.comp ((continuous_subtype_val.comp continuous_fst).prodMk (cont e))
    have m : ∀ᶠ s : X in 𝓝 b, ∀ z∈(univ : Set (AddCircle (3:ℝ))), H s (C.smoothingCircle s e z)∈U := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z _
      have point := (trace E.b b.property).1 e |>.2
      exact c.continuousAt.eventually (op.mem_nhds (atb (point ▸ mem_range_self z)))
    simpa using! m
  have safe := (keep label _ isOpen_ball first).and (keep (!label) _ isClosed_closedBall.isOpen_compl second)
  obtain ⟨ε,ep,valid⟩ := Metric.mem_nhds_iff.mp safe
  filter_upwards [ball_mem_nhds E.b (lt_min dp ep)] with s hs
  have ds' : dist s E.b<min d ε := hs
  have inI : s∈Icc (E.b-d) (E.b+d) := by
    have h := ds'.trans_le (min_le_left ..)
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have close : (⟨s,inI⟩ : X) ∈ ball b ε := ds'.trans_le (min_le_right ..)
  obtain ⟨early,late⟩ := valid close
  obtain ⟨slice,_,surgery⟩ := trace s inI
  rw [←(slice label).2,←(slice (!label)).2]
  refine ⟨fun _ ⟨z,hz⟩ => hz ▸ early z,fun _ ⟨z,hz⟩ => hz ▸ late z,?_⟩
  intro ne
  exact (surgery ne).trans (congrArg₂ Set.union (slice false).2 (slice true).2)

theorem fixed_sphere_near_event {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)
    (H : Space ≃ₜ Space) (r : ℝ)
    (first : MapsTo H (C.componentTrace E.b false) (ball 0 r))
    (second : MapsTo H (C.componentTrace E.b true) (closedBall 0 r)ᶜ) :
    ∀ᶠ s in 𝓝 E.b, MapsTo H (C.componentTrace s false) (ball 0 r) ∧
      MapsTo H (C.componentTrace s true) (closedBall 0 r)ᶜ ∧
      (s≠E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        C.componentTrace s false ∪ C.componentTrace s true) :=
  C.moving_sphere_on_components (fun _ => H) (H.continuous.comp continuous_snd) r false first second

theorem same_sphere_on_both_resolutions {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (split : SphereSeparated (C.componentTrace E.b false) (C.componentTrace E.b true)) :
    ∃ (H : Space ≃ₜ Space) (r x y : ℝ), 0<r ∧ x∈Ioo E.p E.b ∧ y∈Ioo E.b E.q ∧
      IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
      ∀ s∈({x,y}:Set ℝ), MapsTo H (C.componentTrace s false) (ball 0 r) ∧
        MapsTo H (C.componentTrace s true) (closedBall 0 r)ᶜ ∧
        bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          C.componentTrace s false ∪ C.componentTrace s true := by
  obtain ⟨H,r,rp,h₁,h₂⟩ := split
  have near := C.fixed_sphere_near_event H r h₁ h₂
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have l : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds pb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have r' : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q := (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
    ((eventually_lt_nhds bq).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,lx⟩ := (l.and (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y,hy,ry⟩ := (r'.and (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨H,r,x,y,rp,hx,hy,E.before x hx,E.after y hy,?_⟩
  intro s hs
  rcases hs with h|h
  · change s=x at h; subst s; exact ⟨lx.1,lx.2.1,lx.2.2 hx.2.ne⟩
  · change s=y at h; subst s; exact ⟨ry.1,ry.2.1,ry.2.2 hy.1.ne'⟩

end Trefoil.Tangle.MarkedCrossingChart
