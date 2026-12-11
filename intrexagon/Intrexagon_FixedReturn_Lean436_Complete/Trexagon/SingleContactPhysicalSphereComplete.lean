import TrexagonCompat
import SingleContactOriginalSphere
import SingleContactReturnTransport

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private Trefoil.OneHole.corner_one Trefoil.OneHole.edge_reversed from SplitnessTransfer
noncomputable section

set_option maxHeartbeats 1000000 in

theorem localized_single_physical_sphere (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t,j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : Tangle.MarkedCrossingChart E.toCrossingWindow, C.SmoothGeometry →
      ∀ L : Space ≃L[ℝ] Space,
      ∃ (H : Space ≃ₜ Space) (r₀ c ε : ℝ), 0<r₀ ∧ c∈Ioo (0:ℝ) 1 ∧ 0<ε ∧
        MapsTo H (C.componentTrace E.b false) (ball 0 r₀) ∧
        MapsTo H (C.componentTrace E.b true) (closedBall 0 r₀)ᶜ ∧
        (H ⁻¹' sphere 0 r₀) ∩ (edge (K.curve E.a) (K.curve E.b) '' Icc 0 1)=
          {C.crossingPoint} ∧
        (∀ y∈ball C.crossingPoint ε,
          H y=L (y-C.crossingPoint)+c • L (K.curve E.b-K.curve E.a)) ∧
        r₀=c*‖L (K.curve E.b-K.curve E.a)‖ := by
  obtain ⟨δ₁,d₁p,transport⟩ := localized_single_corner_return_transport K span site single exposed active moving
  obtain ⟨δ₂,d₂p,spheres⟩ := localized_single_original_sphere K span site single exposed active moving noHexagon
  refine ⟨min δ₁ δ₂,lt_min d₁p d₂p,?_⟩
  intro E loc C geometry L
  have hw : C.w∈Ioo (0:ℝ) 1 := C.central_fraction_bounds.2.1
  have selected : C.i=i := single C.i ((loc.sites C.i).mp C.site)
  obtain ⟨F,r₀,c,η,rp,cp,ep,firstSphere,secondSphere,cross,patch,normEq⟩ :=
    spheres E (loc.mono (min_le_right δ₁ δ₂)) L C.w hw
  rw [←selected] at firstSphere secondSphere
  have near := fixed_sphere_near_truncation F
    (K.curve '' Icc E.a (E.D.cut C.i).1)
    (K.curve '' Icc (E.D.cut C.i).2 E.b)
    C.crossingPoint (K.curve E.a) (K.curve E.b)
    (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
    (u:=1) (r:=r₀)
    (by simpa only [Trefoil.OneHole.corner_one,
      Trefoil.OneHole.edge_reversed (K.curve E.a) (K.curve (E.D.cut C.i).1),closedArc,shortcut] using firstSphere)
    (by simpa only [Trefoil.OneHole.corner_one,closedArc,shortcut] using! secondSphere)
  have X : edge (K.curve E.a) (K.curve E.b) C.w=C.crossingPoint := C.crossing.symm
  rw [X] at cross patch
  have near' := near.filter_mono (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have lower : ∀ᶠ u in 𝓝[<] (1:ℝ), (0:ℝ)<u :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,⟨sides,up⟩,u1⟩ := ((near'.and lower).and
    (show ∀ᶠ u in 𝓝[<] (1:ℝ),u<1 from self_mem_nhdsWithin)).exists
  obtain ⟨ε,εp,J,fix,first,second,whole⟩ := transport E (loc.mono (min_le_left δ₁ δ₂)) C geometry u ⟨up,u1⟩
  have atX : J C.crossingPoint=C.crossingPoint := fix _ (mem_closedBall_self εp.le)
  let H := J.trans F
  refine ⟨H,r₀,c,min ε η,rp,cp,lt_min εp ep,?_,?_,?_,?_,normEq⟩
  · intro y hy
    apply sides.1
    rw [←first]
    exact mem_image_of_mem _ hy
  · intro y hy
    apply sides.2
    rw [←second]
    exact mem_image_of_mem _ hy
  · ext y
    constructor
    · rintro ⟨hy,onReturn⟩
      have mapped : J y∈(F ⁻¹' sphere 0 r₀) ∩
          (edge (K.curve E.a) (K.curve E.b) '' Icc 0 1) :=
        ⟨hy,whole ▸ mem_image_of_mem J onReturn⟩
      rw [cross] at mapped
      exact J.injective (mapped.trans atX.symm)
    · rintro rfl
      have onSphere : C.crossingPoint∈(F ⁻¹' sphere 0 r₀) ∩
          (edge (K.curve E.a) (K.curve E.b) '' Icc 0 1) := by
        rw [cross]
        exact mem_singleton _
      exact ⟨by simpa only [H,mem_preimage,Homeomorph.trans_apply,atX] using! onSphere.1,onSphere.2⟩
  · intro y hy
    change F (J y)=_
    rw [fix y (ball_subset_closedBall (ball_subset_ball (min_le_left ε η) hy))]
    exact patch y (ball_subset_ball (min_le_right ε η) hy)

end
end Trefoil.OneHole.Extraction
