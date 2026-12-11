import TrexagonCompat
import Trefoil.IsolatedSourceCut

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

theorem isolated_surgeries_split_nearby (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j=i) (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (active : SiteObservation K a t i) :
    ∃ ε > 0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E) (D : Space ≃ₜ Space) (ρ : ℝ), C.i = i ∧ 0 < ρ ∧
        ∀ᶠ s in 𝓝 E.b, MapsTo D (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
          MapsTo D (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
          (s ≠ E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
            range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) := by
  obtain ⟨ε,ep,cuts⟩ := isolated_source_cut_realizes_smoothing K knotted span site single anchor active
  refine ⟨ε,ep,?_⟩
  intro E loc fan
  obtain ⟨C,ci,near⟩ := cuts E loc fan
  obtain ⟨p,G,cut,H,_,_,_,left,right,_⟩ := near.exists
  obtain ⟨W,ρ,rp,inside,outside⟩ := private_loops_split_of_no_trexagon cut noHex
  let D := (H 1).symm.trans W
  have center := C.smoothingCircles_trace.self_of_nhds.1
  rw [(center false).2] at left
  rw [(center true).2] at right
  have first : MapsTo D (C.componentTrace E.b false) (ball 0 ρ) := by
    rw [← left]
    rintro _ ⟨x,hx,rfl⟩
    simpa [D] using! inside hx
  have second : MapsTo D (C.componentTrace E.b true) (closedBall 0 ρ)ᶜ := by
    rw [← right]
    rintro _ ⟨x,hx,rfl⟩
    simpa [D] using! outside hx
  refine ⟨C,D,ρ,ci,rp,?_⟩
  filter_upwards [C.fixed_sphere_near_event D ρ first second,C.smoothingCircles_trace] with s safe tr
  rw [(tr.1 false).2,(tr.1 true).2]
  exact safe

theorem classified_single_site_all_steps_split (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (ruling : ContactRuling K a t) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ∀ x y, ∀ p : IsolatedPassage E i t x y,
        ∃ (F : Slide.SourceFan K E.a p.center) (C : MarkedCrossingChart (p.window F))
          (S : Space ≃ₜ Space) (ρ : ℝ), C.i=i ∧ 0<ρ ∧
          ∀ᶠ s in 𝓝 p.center,
            MapsTo S (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
            MapsTo S (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
            (s≠p.center → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
              range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) := by
  have obs := ruling.fans i ⟨site.1.1,site.1.2.trans span⟩
  obtain ⟨ε,ep,applyWindow⟩ := isolated_surgeries_split_nearby K knotted noHex span site single ruling.anchor (.inr obs)
  refine ⟨ε,ep,?_⟩
  intro E loc x y p
  have center := p.inSweep (Ioo_subset_Icc_self p.interior)
  have turn : p.center∈Ioo E.a (E.a+1) :=
    ⟨E.times.1.trans_le center.1,center.2.trans_lt E.times.2.2.2.2.2⟩
  have base : E.a=a := loc.anchor
  have all : ∀ s∈Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a s) := base ▸ ruling.fans
  obtain ⟨F⟩ := all _ turn
  obtain ⟨C,S,ρ,ci,rp,near⟩ := applyWindow (p.window F) (p.localized_window F loc) F
  exact ⟨F,C,S,ρ,ci,rp,near⟩

structure SplitPhysicalCrossingPair {K : AnalyticKnot} (E : CrossingWindow K) where
  chart : MarkedCrossingChart E
  x : ℝ
  y : ℝ
  before : x∈Ioo E.p E.b
  after : y∈Ioo E.b E.q
  exterior : chart.ExteriorIsotopy x y
  negative : Relative 0 (crossingStrand (chart.height x)) 0 (halfTurn false) {0,1}
  positive : Relative 0 (crossingStrand (chart.height y)) 0 (halfTurn true) {0,1}
  size : |chart.height x|<1/4 ∧ |chart.height y|<1/4
  sphere : Space ≃ₜ Space
  radius : ℝ
  pos : 0<radius
  surgeries : ∀ s∈({x,y} : Set ℝ),
    MapsTo sphere (range (chart.smoothingCircle s false)) (ball 0 radius) ∧
    MapsTo sphere (range (chart.smoothingCircle s true)) (closedBall 0 radius)ᶜ ∧
    bandSmoothing (chart.box s ∘ chordBand (chart.height s)) (E.D.family s)=
      range (chart.smoothingCircle s false) ∪ range (chart.smoothingCircle s true)

theorem split_crossing_pair_of_isolated_loss (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬HasTrefoilHexagon K) {a t i : ℝ} (span : t<a+1)
    (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i) (ruling : ContactRuling K a t) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E → ∀ δ>0, ∃ P : SplitPhysicalCrossingPair E.toCrossingWindow,
      E.b-δ<P.x ∧ P.y<E.b+δ ∧ IsUnknot (E.D.family P.x) ∧ ¬IsUnknot (E.D.family P.y) := by
  obtain ⟨ε,ep,atWindow⟩ := isolated_surgeries_split_nearby K knotted noHex span site single ruling.anchor
    (.inr (ruling.fans i ⟨site.1.1,site.1.2.trans span⟩))
  refine ⟨ε,ep,?_⟩
  intro E loc δ dp
  have turn : E.b∈Ioo E.a (E.a+1) := ⟨E.times.1.trans (E.times.2.1.trans E.times.2.2.1),
    E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)⟩
  have base : E.a=a := loc.anchor
  have fans : ∀ s∈Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a s) := base ▸ ruling.fans
  obtain ⟨fan⟩ := fans E.b turn
  obtain ⟨C,D,ρ,ci,pos,safe⟩ := atWindow E.toCrossingWindow loc fan
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s| < 1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have lo : ∀ᶠ s in 𝓝[<] E.b, s ∈ Ioo (max E.p (E.b-δ)) E.b :=
    ((eventually_gt_nhds (max_lt pb (sub_lt_self _ dp))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hi : ∀ᶠ s in 𝓝[>] E.b, s ∈ Ioo E.b (min E.q (E.b+δ)) :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (lt_min bq (lt_add_of_pos_right _ dp))).filter_mono nhdsWithin_le_nhds)
  have neg := C.local_tangle.filter_mono (nhdsWithin_mono _ (show Iio E.b ⊆ {E.b}ᶜ from fun _ h => h.ne))
  have plus := C.local_tangle.filter_mono (nhdsWithin_mono _ (show Ioi E.b ⊆ {E.b}ᶜ from fun _ h => h.ne'))
  obtain ⟨x,hx,nx,⟨sx,tx⟩,ext⟩ := (lo.and (neg.and (((small.and safe).and C.common_exterior).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨y,hy,ny,⟨sy,ty⟩,xy⟩ := (hi.and (plus.and (((small.and safe).and ext).filter_mono nhdsWithin_le_nhds))).exists
  have left : x∈Ioo E.p E.b := ⟨(le_max_left ..).trans_lt hx.1,hx.2⟩
  have right : y∈Ioo E.b E.q := ⟨hy.1,hy.2.trans_le (min_le_left ..)⟩
  let P : SplitPhysicalCrossingPair E.toCrossingWindow := ⟨C,x,y,left,right,xy,
    by simpa [not_lt_of_ge hx.2.le] using! nx,by simpa [hy.1] using! ny,⟨sx,sy⟩,D,ρ,pos,by
      intro s hs
      rcases hs with h|h
      · obtain rfl : s=x := h; exact ⟨tx.1,tx.2.1,tx.2.2 hx.2.ne⟩
      · obtain rfl : s=y := h; exact ⟨ty.1,ty.2.1,ty.2.2 hy.1.ne'⟩⟩
  exact ⟨P,(le_max_right ..).trans_lt hx.1,hy.2.trans_le (min_le_right ..),E.before _ left,E.after _ right⟩

theorem single_site_excludes_loss_of_split_crossing (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬HasTrefoilHexagon K) {a t i : ℝ} (span : t<a+1)
    (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i) (ruling : ContactRuling K a t)
    (crossing : ∀ (W : CrossingWindow K) (P : SplitPhysicalCrossingPair W),
      IsUnknot (W.D.family P.x) → IsUnknot (W.D.family P.y)) :
    ExcludesLoss K a t i := by
  obtain ⟨ε,ep,choose⟩ := split_crossing_pair_of_isolated_loss K knotted noHex span site single ruling
  refine ⟨ε,ep,?_⟩
  intro E loc
  obtain ⟨P,_,_,unk,kn⟩ := choose E loc 1 one_pos
  exact kn (crossing E.toCrossingWindow P unk)

end
end Trefoil.OneHole.Extraction
