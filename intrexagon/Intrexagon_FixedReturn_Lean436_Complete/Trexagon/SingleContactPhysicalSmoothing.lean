import TrexagonCompat
import SingleContactPrivateLoops
import PhysicalCornerTransport
import MarkedChordSplitNeighborhood

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section

theorem exposed_event_source_fan {K : AnalyticKnot} (E : Event K)
    (exposed : Exposed K E.a) : Nonempty (Slide.SourceFan K E.a E.b) := by
  obtain ⟨i,hi,event⟩ := mem_iUnion₂.mp E.event
  have ind := E.D.transverse i hi E.b event
  have nontangent : ¬endpointTangent K E.a E.b := by
    rintro ⟨k,eq⟩
    let v : Fin 3 → ℝ := ![-k,0,1]
    have relation : ∑ j, v j •
        (![deriv K.curve E.b,K.curve (E.D.cut i).2-K.curve (E.D.cut i).1,
          K.curve E.b-K.curve E.a] : Fin 3 → Space) j=0 := by
      rw [Fin.sum_univ_three]
      change (-k) • deriv K.curve E.b+
        (0:ℝ) • (K.curve (E.D.cut i).2-K.curve (E.D.cut i).1)+
        (1:ℝ) • (K.curve E.b-K.curve E.a)=0
      simp only [zero_smul,one_smul,add_zero,eq,neg_smul,neg_add_cancel]
    have impossible := Fintype.linearIndependent_iff.mp ind v relation 2
    change (1:ℝ)=0 at impossible
    norm_num at impossible
  have turn : E.b∈Ioo E.a (E.a+1) :=
    ⟨E.times.1.trans (E.times.2.1.trans E.times.2.2.1),
      E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)⟩
  exact Slide.sourceFan_exists K E.anchor turn exposed
    (Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K E.anchor turn) nontangent)

private theorem same_event_crossing {K : AnalyticKnot} {E : Event K}
    (C : Tangle.MarkedCrossingChart E.toCrossingWindow) {i v w : ℝ}
    (hi : i∈E.D.sites) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (hit : edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v=
      edge (K.curve E.a) (K.curve E.b) w) :
    C.crossingPoint=edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v := by
  obtain ⟨Y,unique,_⟩ := E.crossing
  obtain ⟨cv,cw,_⟩ := C.central_fraction_bounds
  have first : C.crossingPoint=Y :=
    mem_singleton_iff.mp (unique ▸ (show C.crossingPoint∈E.D.segments ∩ _ from
      ⟨mem_iUnion₂.mpr ⟨C.i,C.site,C.v,Ioo_subset_Icc_self cv,rfl⟩,
        C.w,Ioo_subset_Icc_self cw,C.crossing.symm⟩))
  have second : edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v=Y :=
    mem_singleton_iff.mp (unique ▸ (show _∈E.D.segments ∩ _ from
      ⟨mem_iUnion₂.mpr ⟨i,hi,v,Ioo_subset_Icc_self hv,rfl⟩,
        w,Ioo_subset_Icc_self hw,hit.symm⟩))
  exact first.trans second.symm

private theorem source_unchanged_off_single_cut {K : AnalyticKnot} {E : Event K}
    {i : ℝ} (single : ∀ j∈E.D.sites, j=i) :
    E.D.editedSource '' Icc E.a (E.D.cut i).1=K.curve '' Icc E.a (E.D.cut i).1 ∧
    E.D.editedSource '' Icc (E.D.cut i).2 E.b=K.curve '' Icc (E.D.cut i).2 E.b := by
  constructor <;> apply image_congr <;> intro s hs <;>
    apply E.D.editedSource_retained <;> intro j hj <;> rw [single j hj]
  · exact fun inside => (not_lt_of_ge hs.2) inside.1
  · exact fun inside => (not_lt_of_ge hs.1) inside.2

theorem localized_single_physical_smoothing_split (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ∃ C : Tangle.MarkedCrossingChart E.toCrossingWindow,
        SphereSeparated (C.componentTrace E.b false) (C.componentTrace E.b true) := by
  obtain ⟨ε,ep,originalSplit⟩ :=
    localized_single_original_loops_split K span site single exposed active moving noHexagon
  obtain ⟨δ,dp,straighten⟩ :=
    straightening_at_single_transverse_contact K span site single exposed active moving
  refine ⟨min ε δ,lt_min ep dp,?_⟩
  intro E loc
  have sourceSplit := originalSplit E (loc.mono (min_le_left ..))
  obtain ⟨v,hv,w,hw,hit,_,force⟩ := straighten E (loc.mono (min_le_right ..))
  obtain ⟨F⟩ := exposed_event_source_fan E (by rw [show E.a=a from loc.anchor]; exact exposed)
  obtain ⟨C,η,hη,transport⟩ := Tangle.physical_central_smoothing_to_corner_loops E F
  have only : ∀ j∈E.D.sites, j=i := fun j hj => single j ((loc.sites j).mp hj)
  have activeChart : C.i=i := only C.i C.site
  have samePoint := same_event_crossing C loc.active.1 hv hw hit
  obtain ⟨H,_,_,left,right⟩ := transport η hη.1 le_rfl
  obtain ⟨sameEarly,sameLate⟩ := source_unchanged_off_single_cut only
  rw [activeChart,samePoint,sameEarly] at left
  rw [activeChart,samePoint,sameLate] at right
  have cornerSplit : SphereSeparated
      (K.curve '' Icc E.a (E.D.cut i).1 ∪
        Tangle.cornerArc (edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v)
          (K.curve E.a) (K.curve (E.D.cut i).1) η '' Icc (-1:ℝ) 1)
      (K.curve '' Icc (E.D.cut i).2 E.b ∪
        Tangle.cornerArc (edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v)
          (K.curve E.b) (K.curve (E.D.cut i).2) η '' Icc (-1:ℝ) 1) := by
    by_contra no
    exact force η hη no sourceSplit
  obtain ⟨D,r,rp,first,second⟩ := cornerSplit
  refine ⟨C,H.trans D,r,rp,?_,?_⟩
  · intro x hx
    exact first (left ▸ mem_image_of_mem H hx)
  · intro x hx
    exact second (right ▸ mem_image_of_mem H hx)

theorem localized_single_physical_smoothing_neighborhood (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ∃ (C : Tangle.MarkedCrossingChart E.toCrossingWindow) (H : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        ∀ᶠ s in 𝓝 E.b,
          MapsTo H (range (C.smoothingCircle s false)) (ball 0 r) ∧
          MapsTo H (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ ∧
          (s≠E.b → Tangle.bandSmoothing (C.box s ∘ Tangle.chordBand (C.height s)) (E.D.family s)=
            C.componentTrace s false ∪ C.componentTrace s true) := by
  obtain ⟨ε,ep,central⟩ :=
    localized_single_physical_smoothing_split K span site single exposed active moving noHexagon
  refine ⟨ε,ep,?_⟩
  intro E h
  obtain ⟨C,H,r,rp,first,second⟩ := central E h
  refine ⟨C,H,r,rp,?_⟩
  filter_upwards [C.fixed_sphere_near_event H r first second,C.smoothingCircles_trace] with s safe trace
  rw [(trace.1 false).2,(trace.1 true).2]
  exact safe

end
end Trefoil.OneHole.Extraction
