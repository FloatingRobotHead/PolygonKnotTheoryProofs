import TrexagonCompat
import FocusPhysicalCrossingChart

namespace Trefoil.MovingFocus.PhysicalCrossing
open Set Filter Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 1200000 in

theorem actual_focal_crossing_charts (K : AnalyticKnot)
    (F : Space ≃L[ℝ] CutPoint) (anchor focus outer : ℝ) {b : ℝ}
    (longitudinal : 0<deriv (originalScreenX K F anchor focus) 0)
    (between : 0<originalScreenX K F anchor focus 0)
    (ahead : originalScreenX K F anchor focus 0<originalScreenX K F anchor outer 0)
    (focalY : (originalScreenY_analytic K F anchor focus 0).order=2)
    (focalZzero : originalScreenZ K F anchor focus 0=0)
    (bp : 0<b)
    (focalZ : Tendsto (fun s => originalScreenZ K F anchor focus s/s^3) (𝓝[≠] 0) (𝓝 b))
    (outerYzero : originalScreenY K F anchor outer 0=0)
    (outerYtransverse : deriv (originalScreenY K F anchor outer) 0≠0)
    (outerZ : (originalScreenZ_analytic K F anchor outer 0).order=2) :
    let x := sourceX K F anchor focus
    let y := sourceY K F anchor focus
    let z := sourceZ K F anchor focus
    ∃ r>0, ∃ s : C(Time,ℝ), ∃ box : (ℝ × ℂ) ≃ₜ Space,
      s 0= -r ∧ s 1=r ∧ StrictMono s ∧ (∀ u, s u∈Icc (-r) r) ∧
      (∀ u, x (s u)=(1-(u:ℝ))*x (-r)+(u:ℝ)*x r) ∧
      (∀ p, box p=K.curve anchor+F.symm (x (-r)+(x r-x (-r))*p.1,p.2.im,p.2.re)) ∧
      (∃ u₀ : Time, s u₀=0 ∧ (u₀:ℝ)∈Ioo (1/4:ℝ) (3/4)) ∧
      ∃ τ d ψ : ℝ → ℝ, AnalyticAt ℝ τ 0 ∧ τ 0=0 ∧
        (∀ᶠ t in 𝓝 (0:ℝ), τ (originalScreenY K F anchor outer t/originalScreenX K F anchor outer t)=t) ∧
        ∃ δ₀>0, ∃ ε>0, ∀ θ : ℝ, |θ|<ε →
          F (K.curve (outer+τ θ)-K.curve anchor)=outerPoint d ψ θ ∧
          (∀ u, x (s u)/d θ∈Ioo (0:ℝ) 1) ∧
          ∀ δ∈Icc (0:ℝ) δ₀,
            (∀ u : Time,
              box ((u:ℝ),sourceGraph y z s δ u)=
                regularizedOriginalPoint K F focus (s u) (δ*plateauTaper (1/4) u) ∧
              box ((u:ℝ),chordGraph x s ψ θ u)=
                edge (K.curve anchor) (K.curve (outer+τ θ)) (x (s u)/d θ)) ∧
            (θ≠0 → Tangle.Relative (sourceGraph y z s δ) (chordGraph x s ψ θ)
              (elbow (sourceGraph y z s 0 0) 0 (sourceGraph y z s 0 1))
              (elbow (chordGraph x s ψ θ 0) (turnMark (decide (0<θ))) (chordGraph x s ψ θ 1)) {0,1} ∧
              Tangle.Relative (sourceGraph y z s 0) (chordGraph x s ψ θ)
                (sourceGraph y z s δ) (chordGraph x s ψ θ) {0,1}) := by
  let x := sourceX K F anchor focus
  let y := sourceY K F anchor focus
  let z := sourceZ K F anchor focus
  let X := originalScreenX K F anchor outer
  let Y := originalScreenY K F anchor outer
  let Z := originalScreenZ K F anchor outer
  obtain ⟨τ,d,ψ,aτ,ad,⟨aψ,ψorder⟩,τ0,d0,pencil,inverse⟩ :=
    analytic_source_endpoint_pencil X Y Z (originalScreenX_analytic K F anchor outer 0)
      (originalScreenY_analytic K F anchor outer 0) (originalScreenZ_analytic K F anchor outer 0)
      (between.trans ahead).ne' outerYzero outerYtransverse outerZ
  let upper := (x 0+X 0)/2
  have xUpper : x 0<upper := by dsimp [upper,x,sourceX,X]; linarith
  have upperFar : upper<d 0 := by rw [d0]; dsimp [upper,x,sourceX,X]; linarith
  obtain ⟨r,rp,s,s0,s1,sm,srange,station,gap,bounds,focusCore,δ₀,δp,ε₀,ε₀p,resolutions⟩ :=
    coordinate_focal_resolutions x y z (originalScreenX_analytic K F anchor focus 0)
      longitudinal between xUpper (originalScreenY_analytic K F anchor focus 0) focalY focalZzero
      bp focalZ aψ ψorder
  let box := longitudinalBox F (K.curve anchor) (x (-r)) (x r) gap
  have far : ∀ᶠ θ in 𝓝 (0:ℝ), upper<d θ := ad.continuousAt.tendsto.eventually_const_lt upperFar
  obtain ⟨ε₁,ε₁p,window⟩ := Metric.mem_nhds_iff.mp (pencil.and far)
  refine ⟨r,rp,s,box,s0,s1,sm,srange,station,fun _ => rfl,focusCore,
    τ,d,ψ,aτ,τ0,inverse,δ₀,δp,min ε₀ ε₁,lt_min ε₀p ε₁p,?_⟩
  intro θ near
  have hθ : θ∈Metric.ball (0:ℝ) ε₁ := by
    simpa [Metric.mem_ball,Real.dist_eq] using! near.trans_le (min_le_right ε₀ ε₁)
  have point : F (K.curve (outer+τ θ)-K.curve anchor)=outerPoint d ψ θ :=
    (window hθ).1.symm
  have dp : 0<d θ := (bounds 0).1.trans ((bounds 0).2.trans (window hθ).2)
  refine ⟨point,fun u => ⟨div_pos (bounds u).1 dp,
    (div_lt_one dp).mpr ((bounds u).2.trans (window hθ).2)⟩,?_⟩
  intro δ hδ
  refine ⟨fun u => ⟨longitudinalBox_source K F anchor focus r s station gap δ u,?_⟩,?_⟩
  · exact longitudinalBox_chord K F anchor focus r s station gap
      (outer+τ θ) (d θ) (ψ θ) θ dp.ne' point u
  · intro nonzero
    have current := (resolutions θ (near.trans_le (min_le_left ..)) nonzero δ hδ).2
    have initial := (resolutions θ (near.trans_le (min_le_left ..)) nonzero 0 ⟨le_rfl,δp.le⟩).2
    exact ⟨current,relative_trans initial (relative_symm current)⟩

theorem actual_focal_regularization_spatial (K : AnalyticKnot)
    (F : Space ≃L[ℝ] CutPoint) (anchor focus outer : ℝ) {b : ℝ}
    (longitudinal : 0<deriv (originalScreenX K F anchor focus) 0)
    (between : 0<originalScreenX K F anchor focus 0)
    (ahead : originalScreenX K F anchor focus 0<originalScreenX K F anchor outer 0)
    (focalY : (originalScreenY_analytic K F anchor focus 0).order=2)
    (focalZzero : originalScreenZ K F anchor focus 0=0)
    (bp : 0<b)
    (focalZ : Tendsto (fun s => originalScreenZ K F anchor focus s/s^3) (𝓝[≠] 0) (𝓝 b))
    (outerYzero : originalScreenY K F anchor outer 0=0)
    (outerYtransverse : deriv (originalScreenY K F anchor outer) 0≠0)
    (outerZ : (originalScreenZ_analytic K F anchor outer 0).order=2) :
    ∃ r>0, ∃ s : C(Time,ℝ), ∃ box : (ℝ × ℂ) ≃ₜ Space, ∃ τ d : ℝ → ℝ,
      s 0= -r ∧ s 1=r ∧ StrictMono s ∧ (∀ u, s u∈Icc (-r) r) ∧
      (∃ u₀ : Time, s u₀=0 ∧ (u₀:ℝ)∈Ioo (1/4:ℝ) (3/4)) ∧
      AnalyticAt ℝ τ 0 ∧ τ 0=0 ∧
      ∃ δ₀>0, ∃ ε>0, ∀ θ : ℝ, |θ|<ε → θ≠0 → ∀ δ∈Icc (0:ℝ) δ₀,
        let w := fun u : Time => sourceX K F anchor focus (s u)/d θ
        (∀ u, w u∈Ioo (0:ℝ) 1) ∧
        ∃ H : Time → Space ≃ₜ Space,
          Continuous (fun v : Time × Space => H v.1 v.2) ∧
          Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
          (∀ x, H 0 x=x) ∧
          (∀ t x, (box.symm x).1∉Ioo (0:ℝ) 1 ∨ 1≤‖(box.symm x).2‖ → H t x=x) ∧
          (∀ u : Time,
            H 1 (K.curve (focus+s u))=
              regularizedOriginalPoint K F focus (s u) (δ*plateauTaper (1/4) u) ∧
            H 1 (edge (K.curve anchor) (K.curve (outer+τ θ)) (w u))=
              edge (K.curve anchor) (K.curve (outer+τ θ)) (w u)) ∧
          (∀ t, H t (K.curve (focus-r))=K.curve (focus-r) ∧
            H t (K.curve (focus+r))=K.curve (focus+r) ∧
            H t (edge (K.curve anchor) (K.curve (outer+τ θ)) (w 0))=
              edge (K.curve anchor) (K.curve (outer+τ θ)) (w 0) ∧
            H t (edge (K.curve anchor) (K.curve (outer+τ θ)) (w 1))=
              edge (K.curve anchor) (K.curve (outer+τ θ)) (w 1)) := by
  obtain ⟨r,rp,s,box,s0,s1,sm,srange,station,chart,core,τ,d,ψ,aτ,τ0,_,δ₀,δp,ε,εp,all⟩ :=
    actual_focal_crossing_charts K F anchor focus outer longitudinal between ahead focalY focalZzero
      bp focalZ outerYzero outerYtransverse outerZ
  refine ⟨r,rp,s,box,τ,d,s0,s1,sm,srange,core,aτ,τ0,δ₀,δp,ε,εp,?_⟩
  intro θ near nonzero δ hδ
  let x := sourceX K F anchor focus
  let y := sourceY K F anchor focus
  let z := sourceZ K F anchor focus
  let p := sourceGraph y z s 0
  let q := chordGraph x s ψ θ
  let P := sourceGraph y z s δ
  have current := (all θ near).2.2 δ hδ
  have initial := (all θ near).2.2 0 ⟨le_rfl,δp.le⟩
  obtain ⟨H,hc,hi,h0,fixed,moves,ends⟩ :=
    relative_in_physical_box box p q P q (current.2 nonzero).2
  have atSource (u : Time) : box ((u:ℝ),p u)=K.curve (focus+s u) := by
    simpa [p,y,z,regularizedOriginalPoint, ← Prod.zero_eq_mk] using! (initial.1 u).1
  have atTarget (u : Time) : box ((u:ℝ),P u)=
      regularizedOriginalPoint K F focus (s u) (δ*plateauTaper (1/4) u) := (current.1 u).1
  have atChord (u : Time) : box ((u:ℝ),q u)=
      edge (K.curve anchor) (K.curve (outer+τ θ)) (x (s u)/d θ) := (current.1 u).2
  refine ⟨(all θ near).2.1,H,hc,hi,h0,fixed,?_,?_⟩
  · intro u
    simpa only [atSource,atTarget,atChord] using! moves u
  · intro t
    have ss0 : box (0,p 0)=K.curve (focus-r) := by simpa [s0,sub_eq_add_neg] using! atSource 0
    have ss1 : box (1,p 1)=K.curve (focus+r) := by simpa [s1] using! atSource 1
    have cc0 : box (0,q 0)=edge (K.curve anchor) (K.curve (outer+τ θ)) (x (s 0)/d θ) := atChord 0
    have cc1 : box (1,q 1)=edge (K.curve anchor) (K.curve (outer+τ θ)) (x (s 1)/d θ) := atChord 1
    simpa only [ss0,ss1,cc0,cc1] using! ends t

end
end Trefoil.MovingFocus.PhysicalCrossing
