import TrexagonCompat
import RecenteredSphereFamily

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem sphere_family_for_actual_narrowed_bands {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (geometry : C.SmoothGeometry)
    (L : ℝ → Space ≃L[ℝ] Space)
    (jointL : Continuous (fun p : ℝ × Space => L p.1 p.2))
    (inverseL : Continuous (fun p : ℝ × Space => (L p.1).symm p.2))
    (G : Space ≃ₜ Space) {r c δ : ℝ} (rp : 0<r) (cp : 0<c) (dp : 0<δ)
    (first : MapsTo G (C.componentTrace E.b false) (ball 0 r))
    (second : MapsTo G (C.componentTrace E.b true) (closedBall 0 r)ᶜ)
    (single : (G ⁻¹' sphere 0 r) ∩
      (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)={C.crossingPoint})
    (patch : ∀y∈ball C.crossingPoint δ,
      G y=L E.b (y-C.crossingPoint)+
        c • L E.b (K.curve E.b-K.curve E.a))
    (radius : r=c*‖L E.b (K.curve E.b-K.curve E.a)‖) :
    ∃ (H : ℝ → Space ≃ₜ Space) (R : C(ℝ,ℝ)),
      Continuous (fun p : ℝ × Space => H p.1 p.2) ∧
      Continuous (fun p : ℝ × Space => (H p.1).symm p.2) ∧
      H E.b=G ∧ R E.b=r ∧
      (∀s y,y∈ball C.crossingPoint δ →
        H s y=L s (y-C.returnMidpoint s)+
          c • L s (K.curve s-K.curve E.a)) ∧
      ∀ᶠ s in 𝓝 E.b, 0<R s ∧
        MapsTo (H s) (C.componentTrace s false) (ball 0 (R s)) ∧
        MapsTo (H s) (C.componentTrace s true) (closedBall 0 (R s))ᶜ ∧
        (s≠E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          C.componentTrace s false ∪ C.componentTrace s true) ∧
        ∃q : Time,q.val<1 ∧ Nonempty (SpanningSphereSection
          (narrowBand (C.box s ∘ chordBand (C.height s)) q) (H s) (R s)) := by
  let U (s : ℝ) := K.curve s-K.curve E.a
  let Q := C.returnMidpoint
  have continuousU : Continuous U := (K.analytic.contDiff (n:=1)).continuous.sub continuous_const
  have continuousQ : Continuous Q := C.returnMidpoint_continuous
  let H := recenteredSphere G L U Q E.b c
  have forward : Continuous (fun p : ℝ × Space => H p.1 p.2) :=
    recenteredSphere_continuous G L U Q E.b c jointL continuousU continuousQ
  have inverse : Continuous (fun p : ℝ × Space => (H p.1).symm p.2) :=
    recenteredSphere_inverse_continuous G L U Q E.b c jointL
      inverseL continuousU continuousQ
  have continuousLU : Continuous (fun s : ℝ => L s (U s)) :=
    jointL.comp (continuous_id.prodMk continuousU)
  let R : C(ℝ,ℝ) := ⟨fun s => c*‖L s (U s)‖,continuous_const.mul continuousLU.norm⟩
  let N : C(ℝ,Space) := ⟨fun s => L s (Q E.b-Q s)+c • L s (U s),
    (jointL.comp
      (continuous_id.prodMk (continuous_const.sub continuousQ))).add
      ((continuous_const (y := c)).smul continuousLU)⟩
  have Hbase : H E.b=G := recenteredSphere_base G L U Q E.b c
  have Rbase : R E.b=r := radius.symm
  have basePatch : ∀y∈ball (Q E.b) δ,G y=L E.b (y-Q E.b)+c • L E.b (U E.b) := by
    simpa only [Q,C.returnMidpoint_base] using! patch
  have movingPatch : ∀s y,y∈ball C.crossingPoint δ →
      H s y=L s (y-Q s)+c • L s (U s) := by
    intro s y hy
    apply recenteredSphere_patch G L U Q E.b c basePatch s y
    simpa only [Q,C.returnMidpoint_base] using! hy
  have nearby := C.moving_sphere_near_event H R forward
    (by rw [Hbase,Rbase];exact first) (by rw [Hbase,Rbase];exact second)
  have positive : ∀ᶠs in 𝓝 E.b,0<R s :=
    R.continuous.continuousAt.eventually (Ioi_mem_nhds (Rbase.symm ▸ rp))
  have distinct : K.curve E.a≠K.curve E.b :=
    (OneHole.Extraction.curve_distinct_short K
      (E.times.1.trans (E.times.2.1.trans E.times.2.2.1))
      (E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2))).symm
  have sections := C.narrow_sphere_sections_near_event_family
    (fun s => (geometry.spatialSmooth s).1) H L R N forward jointL
    (c:=c) (δ:=δ) (Rbase.symm ▸ rp) cp.ne' dp
    (by simp only [N,ContinuousMap.coe_mk,sub_self,map_zero,zero_add,U]) distinct
    (by rw [Hbase,Rbase];simpa only [←C.crossing] using! single) ?_
  · refine ⟨H,R,forward,inverse,Hbase,Rbase,movingPatch,?_⟩
    filter_upwards [nearby,positive,sections] with s side pos piece
    exact ⟨pos,side.1,side.2.1,side.2.2,piece⟩
  · filter_upwards [] with s
    intro y hy
    have h : y∈ball C.crossingPoint δ := by simpa only [←C.crossing] using! hy
    rw [movingPatch s y h]
    change L s (y-Q s)+c • L s (U s)=
      L s (y-edge (K.curve E.a) (K.curve E.b) C.w)+
        (L s (Q E.b-Q s)+c • L s (U s))
    rw [show edge (K.curve E.a) (K.curve E.b) C.w=Q E.b from C.crossing.symm.trans C.returnMidpoint_base.symm]
    simp only [map_sub]
    abel

end
end Trefoil.Tangle.MarkedCrossingChart
