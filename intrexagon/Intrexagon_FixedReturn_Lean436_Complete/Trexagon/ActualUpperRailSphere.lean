import TrexagonCompat
import ActualSphereFamily
import PhysicalUpperRailGerms
import UpperRailRegularity
import PhysicalUpperRailPassage

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem sphere_family_for_actual_upper_rails {K : AnalyticKnot} {E : OneHole.Event K}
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
    ∀ᶠ s in 𝓝[≠] E.b,
      Nonempty (TransverseUpperRailSphere (C.box s) (C.height s) (E.D.family s)) := by
  obtain ⟨H,R,forward,_,Hbase,Rbase,movingPatch,nearby⟩ :=
    C.sphere_family_for_actual_narrowed_bands geometry L jointL inverseL G
      rp cp dp first second single patch radius
  let U (s : ℝ) := K.curve s-K.curve E.a
  let Q := C.returnMidpoint
  have continuousU : Continuous U := (K.analytic.contDiff (n:=1)).continuous.sub continuous_const
  have continuousQ : Continuous Q := C.returnMidpoint_continuous
  have continuousLU : Continuous (fun s : ℝ => L s (U s)) :=
    jointL.comp (continuous_id.prodMk continuousU)
  let N : C(ℝ,Space) := ⟨fun s => L s (Q E.b-Q s)+c • L s (U s),
    (jointL.comp
      (continuous_id.prodMk (continuous_const.sub continuousQ))).add
      ((continuous_const (y := c)).smul continuousLU)⟩
  have distinct : K.curve E.a≠K.curve E.b :=
    (OneHole.Extraction.curve_distinct_short K
      (E.times.1.trans (E.times.2.1.trans E.times.2.2.1))
      (E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2))).symm
  have germs := C.upper_rail_germs_near_event_family H L R N forward jointL
    (c:=c) (δ:=δ) (Rbase.symm ▸ rp) cp.ne' dp
    (by simp only [N,ContinuousMap.coe_mk,sub_self,map_zero,zero_add,U]) distinct
    (by rw [Hbase,Rbase];simpa only [←C.crossing] using! single) ?_
  · filter_upwards [germs.filter_mono nhdsWithin_le_nhds,
      nearby.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s germ sides ne
    obtain ⟨positive,z,hz,V,W,ε,εp,tangent,transverse,one,rounded⟩ := germ
    have railEq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        C.box s (bandUpperCoordinates (C.height s) (t,0))=
          physicalBandExtension (C.box s) (C.height s) (t,1) := by
      rw [bandUpperCoordinates_eq_on_interval (C.height s) ht]
      simp [physicalBandExtension,chordBandExtension]
    have atRoot := railEq z (Ioo_subset_Icc_self hz)
    have hit : ‖H s (C.box s (bandUpperCoordinates (C.height s) (z,0)))‖=R s := by
      rw [atRoot]
      exact mem_sphere_zero_iff_norm.mp ((one z (Ioo_subset_Icc_self hz)).mpr rfl)
    have derivative : HasDerivAt
        (fun t : ℝ => C.box s (bandUpperCoordinates (C.height s) (t,0))) V z := by
      apply tangent.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
      exact railEq t (Ioo_subset_Icc_self ht)
    obtain ⟨F,regular,nonzero⟩ := upper_rail_strict_regular (C.box s)
      (geometry.spatialSmooth s).1 (H s) (L s) positive hz εp hit V W derivative transverse
      (by rw [atRoot];exact rounded)
    refine ⟨{
      chart := H s
      radius := R s
      pos := positive
      point := z
      interior := hz
      misses := ?_
      unique := ?_
      derivative := F
      regular := regular
      transverse := nonzero }⟩
    · intro x hx eq
      rw [sides.2.2.2.1 ne] at hx
      rcases hx with hx|hx
      · have inside := sides.2.1 hx
        rw [mem_ball_zero_iff] at inside
        exact (ne_of_lt inside) eq
      · have outside := sides.2.2.1 hx
        apply outside
        rw [mem_closedBall_zero_iff,eq]
    · intro t
      rw [railEq t t.property]
      exact (mem_sphere_zero_iff_norm).symm.trans (one t t.property)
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
