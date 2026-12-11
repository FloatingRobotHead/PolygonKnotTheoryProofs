import TrexagonCompat
import NondevelopableComparisonTangle

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem compact_open_condition {W X Y : Type*} [TopologicalSpace W]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (f : W×X → Y) (cont : Continuous f) {O : Set Y} (openO : IsOpen O)
    {z : W} (base : ∀ x, f (z,x)∈O) :
    ∀ᶠ w in 𝓝 z, ∀ x, f (w,x)∈O := by
  let bad : Set (W×X) := f ⁻¹' Oᶜ
  have closed : IsClosed bad := openO.isClosed_compl.preimage cont
  have outside : z∈(Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨w,x⟩,h,rfl⟩
    exact h (base x)
  have near := ((isClosedMap_fst_of_compactSpace bad closed).isOpen_compl).mem_nhds outside
  filter_upwards [near] with w hw
  intro x
  by_contra hx
  exact hw ⟨(w,x),hx,rfl⟩

theorem height_test_of_on_slit {d : ℂ} {«over» : Bool}
    (h : sideRotation «over»*d∈Complex.slitPlane) (zero : d.re=0) :
    if «over» then 0<d.im else d.im<0 := by
  cases «over» <;> simpa [sideRotation,Complex.mem_slitPlane_iff,
    Complex.mul_re,Complex.mul_im,zero] using h

theorem crossing_type_persists {W : Type*} [TopologicalSpace W]
    (p q : W → C(Time,ℂ)) (cp : Continuous p) (cq : Continuous q)
    («over» : Bool) {z : W}
    (inside : ∀ u, ‖p z u‖<1 ∧ ‖q z u‖<1)
    (left : 0<(q z 0-p z 0).re) (right : (q z 1-p z 1).re<0)
    (test : ∀ u, (q z u-p z u).re=0 →
      if «over» then 0<(q z u-p z u).im else (q z u-p z u).im<0) :
    ∀ᶠ w in 𝓝 z,
      (∀ u, ‖p w u‖<1 ∧ ‖q w u‖<1) ∧
      (0<(q w 0-p w 0).re ∧ (q w 1-p w 1).re<0) ∧
      (∀ u, (q w u-p w u).re=0 →
        if «over» then 0<(q w u-p w u).im else (q w u-p w u).im<0) ∧
      Tangle.Relative (p w) (q w) (elbow (p w 0) 0 (p w 1))
        (elbow (q w 0) (turnMark «over») (q w 1)) {0,1} := by
  have pc : Continuous (fun v : W×Time => p v.1 v.2) :=
    continuous_eval.comp ((cp.comp continuous_fst).prodMk continuous_snd)
  have qc : Continuous (fun v : W×Time => q v.1 v.2) :=
    continuous_eval.comp ((cq.comp continuous_fst).prodMk continuous_snd)
  have pn := compact_open_condition _ pc Metric.isOpen_ball
    (z:=z) (fun u => show p z u∈Metric.ball (0:ℂ) 1 by simpa using! (inside u).1)
  have qn := compact_open_condition _ qc Metric.isOpen_ball
    (z:=z) (fun u => show q z u∈Metric.ball (0:ℂ) 1 by simpa using! (inside u).2)
  have sn := compact_open_condition
    (fun v : W×Time => sideRotation «over»*(q v.1 v.2-p v.1 v.2))
    (continuous_const.mul (qc.sub pc)) Complex.isOpen_slitPlane
    (z:=z) (fun u => on_slit_of_height_test (test u))
  have at0 : Continuous (fun w => (q w 0-p w 0).re) :=
    (Complex.continuous_re.comp (qc.sub pc)).comp (continuous_id.prodMk continuous_const)
  have at1 : Continuous (fun w => (q w 1-p w 1).re) :=
    (Complex.continuous_re.comp (qc.sub pc)).comp (continuous_id.prodMk continuous_const)
  have ln := continuousAt_const.eventually_lt at0.continuousAt left
  have rn := at1.continuousAt.eventually_lt continuousAt_const right
  filter_upwards [pn,qn,sn,ln,rn] with w pw qw sw lw rw
  have small : ∀ u, ‖p w u‖<1 ∧ ‖q w u‖<1 := by
    intro u
    exact ⟨by simpa using! pw u,by simpa using! qw u⟩
  have sign (u) := height_test_of_on_slit (sw u)
  exact ⟨small,⟨lw,rw⟩,sign,crossing_with_actual_ends _ _ «over» small lw rw sign⟩

theorem finite_crossing_types_persist {ι W : Type*} [Finite ι] [TopologicalSpace W]
    (p q : ι → W → C(Time,ℂ)) (cp : ∀ i, Continuous (p i)) (cq : ∀ i, Continuous (q i))
    («over» : ι → Bool) {z : W}
    (inside : ∀ i u, ‖p i z u‖<1 ∧ ‖q i z u‖<1)
    (left : ∀ i, 0<(q i z 0-p i z 0).re)
    (right : ∀ i, (q i z 1-p i z 1).re<0)
    (test : ∀ i u, (q i z u-p i z u).re=0 →
      if «over» i then 0<(q i z u-p i z u).im else (q i z u-p i z u).im<0) :
    ∀ᶠ w in 𝓝 z, ∀ i,
      Tangle.Relative (p i w) (q i w) (elbow (p i w 0) 0 (p i w 1))
        (elbow (q i w 0) (turnMark («over» i)) (q i w 1)) {0,1} := by
  apply Filter.eventually_all.mpr
  intro i
  exact (crossing_type_persists (p i) (q i) (cp i) (cq i) («over» i)
    (inside i) (left i) (right i) (test i)).mono (fun _ h => h.2.2.2)

end
end Trefoil.Nondevelopable
