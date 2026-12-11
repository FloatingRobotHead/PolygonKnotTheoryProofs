import TrexagonCompat
import Trefoil.ReflectedCrossingBand
import Trefoil.FixedCrossingDetour
import Trefoil.IsolatedSplitPassage

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

structure TransverseBandSphere (D : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (S : Set Space) where
  chart : Space ≃ₜ Space
  radius : ℝ
  pos : 0<radius
  misses : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖chart x‖≠radius
  spanning : SpanningBandIntersection (D.trans chart) k radius
  derivative : (ℝ × ℂ) →L[ℝ] ℝ
  regular : HasStrictFDerivAt (fun p => ‖chart (D p)‖) derivative ((spanning.arc 0).1.val,0)
  transverse : derivative (1,0)≠0

private theorem nonzero_of_model {k : ℝ} {e : Bool}
    (model : Relative 0 (crossingStrand k) 0 (halfTurn e) {0,1}) : k≠0 := by
  rintro rfl
  let z : Time := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨H,_,_,rail,_,_⟩ := model
  have vanishes : crossingStrand 0 z=0 := by
    apply Complex.ext <;> norm_num [crossingStrand,z]
  have q := (rail z).2
  rw [vanishes] at q
  have b := congrArg Prod.snd ((rail z).1.symm.trans q)
  change 0=halfTurn e z at b
  have nz : ‖halfTurn e z‖=1/2 := by cases e <;> simp [halfTurn,norm_mul,Complex.norm_exp]
  rw [←b,norm_zero] at nz; norm_num at nz

end
end Trefoil.Tangle

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

theorem physical_crossing_of_spanning_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) :
    ∀ᶠ s in 𝓝[<] E.b, ∀ᶠ t in 𝓝[>] E.b,
      TransverseBandSphere (C.box s) (C.height s) (E.D.family s) →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  have left : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have right : 𝓝[>] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have win : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  obtain ⟨U,mem,common⟩ := C.resolution_on_original_exterior true fan
  filter_upwards [left mem,C.local_tangle.filter_mono left,
    (C.cylinder_trace.and (small.and win)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s inU model ds sb
  have neg : Relative 0 (crossingStrand (C.height s)) 0 (halfTurn false) {0,1} := by
    simpa only [show decide (E.b<s)=false from decide_eq_false (not_lt_of_ge (le_of_lt sb))] using! model
  filter_upwards [right mem,C.local_tangle.filter_mono right,
    small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t inV modelT st bt
  intro sphere
  have pos : Relative 0 (crossingStrand (C.height t)) 0 (halfTurn true) {0,1} := by
    simpa only [show decide (E.b<t)=true from decide_eq_true bt] using! modelT
  have cs : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self ds.2.2)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  have twist := crossing_on_original_exterior_of_spanning_arc (C.box s) cs sphere.chart
    (nonzero_of_model neg) ds.2.1 st neg pos ds.1 sphere.pos sphere.misses sphere.spanning sphere.regular sphere.transverse
  exact twist.trans (common s inU t inV _ pos pos)

noncomputable def UnknottedSliceBandSpheres {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (first : Bool) : Prop :=
  ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s first)) (range (C.smoothingCircle s (!first))) →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))

theorem unknot_iff_of_eventually_split_band_sphere_label {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) (first : Bool)
    (split : SphereSeparated (range (C.smoothingCircle E.b first)) (range (C.smoothingCircle E.b (!first))))
    (sphere_of_unknot : UnknottedSliceBandSpheres C first) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family t)) := by
  obtain ⟨W,r,rp,inside,outside⟩ := split
  have tr := C.smoothingCircles_trace.self_of_nhds.1
  rw [(tr first).2] at inside
  rw [(tr (!first)).2] at outside
  have sphere := C.moving_sphere_on_components (fun _ => W) (W.continuous.comp continuous_snd) r first inside outside
  obtain ⟨U,hu,replacePos⟩ := C.resolution_on_original_exterior true fan
  obtain ⟨V,hv,replaceNeg⟩ := C.resolution_on_original_exterior false fan
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have near : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.p E.q := isOpen_Ioo.mem_nhds ⟨E.times.2.2.1,E.times.2.2.2.1⟩
  have inputs := C.cylinder_trace.and (small.and (near.and (sphere.and C.smoothingCircles_trace)))
  have info : ∀ᶠ s in 𝓝[≠] E.b,
      (∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (C.box s (z.val,w)∈E.D.family s ↔ w=0 ∨ w=crossingStrand (C.height s) z)) ∧
      IsCompact (E.D.family s) ∧ |C.height s|<1/4 ∧
      Relative 0 (crossingStrand (C.height s)) 0 (halfTurn (decide (E.b<s))) {0,1} ∧
      (IsUnknot (E.D.family s) → Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) := by
    filter_upwards [inputs.filter_mono nhdsWithin_le_nhds,C.local_tangle,self_mem_nhdsWithin,sphere_of_unknot] with s ds model ne getSphere
    obtain ⟨trc,sk,win,⟨left,right,surg⟩,circles,_⟩ := ds
    have hs : s∈Icc E.L E.R := ⟨(E.times.2.1.trans win.1).le,(win.2.trans E.times.2.2.2.2.1).le⟩
    have cs : IsCompact (E.D.family s) := by
      rw [E.D.family_eq_editedSource hs]
      exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
    rw [←(circles first).2] at left
    rw [←(circles (!first)).2] at right
    have eq := surg ne
    rw [←(circles false).2,←(circles true).2] at eq
    exact ⟨trc,cs,sk,model,fun unk => getSphere unk
      ((C.box s).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model model))) (fun e => (circles e).1)
      eq ⟨W,r,rp,left,right⟩⟩
  refine ⟨_,inter_mem hu (inter_mem hv info),?_⟩
  rintro s ⟨su,sv,ts,cs,sk,ms,getS⟩ sb t ⟨tu,tv,tt,ct,tk,mt,getT⟩ bt
  have neg : Relative 0 (crossingStrand (C.height s)) 0 (halfTurn false) {0,1} := by simpa [not_lt_of_ge sb.le] using! ms
  have pos : Relative 0 (crossingStrand (C.height t)) 0 (halfTurn true) {0,1} := by simpa [bt] using! mt
  constructor
  · intro unk; obtain ⟨B⟩ := getS unk
    have move := crossing_on_original_exterior_of_spanning_arc (C.box s) cs B.chart
      (nonzero_of_model neg) sk tk neg pos ts B.pos B.misses B.spanning B.regular B.transverse
    exact (move.trans (replacePos s su t tu _ pos pos)).symm.trans unk
  · intro unk; obtain ⟨B⟩ := getT unk
    have move := crossing_on_original_exterior_from_positive (C.box t) ct B.chart
      (nonzero_of_model pos) tk sk pos neg tt B.pos B.misses B.spanning B.regular B.transverse
    exact (move.trans (replaceNeg t tv s sv _ neg neg)).symm.trans unk

theorem unknot_iff_of_eventually_split_band_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (split : SphereSeparated (range (C.smoothingCircle E.b false)) (range (C.smoothingCircle E.b true)))
    (sphere_of_unknot : ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family t)) :=
  unknot_iff_of_eventually_split_band_sphere_label C fan false split sphere_of_unknot

theorem unknot_iff_of_split_smoothing_and_band_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (split : SphereSeparated (range (C.smoothingCircle E.b false)) (range (C.smoothingCircle E.b true)))
    (sphere_of_unknot : ∀ s∈Ioo E.p E.q, s≠E.b → IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family t)) := by
  apply unknot_iff_of_eventually_split_band_sphere C fan split
  have near : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.p E.q := isOpen_Ioo.mem_nhds ⟨E.times.2.2.1,E.times.2.2.2.1⟩
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s win ne
  exact sphere_of_unknot s win ne

theorem single_site_excludes_loss_of_band_sphere (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (ruling : ContactRuling K a t)
    (sphere_of_unknot : ∀ (E : CrossingWindow K) (C : MarkedCrossingChart E) (s : ℝ),
      s∈Ioo E.p E.b → IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) :
    ExcludesLoss K a t i := by
  obtain ⟨ε,ep,split⟩ := isolated_surgeries_split_nearby K knotted noHex span site single ruling.anchor
    (.inr (ruling.fans i ⟨site.1.1,site.1.2.trans span⟩))
  refine ⟨ε,ep,?_⟩
  intro E loss
  obtain ⟨aL,lp,pb,bq,qr,ra⟩ := E.times
  have turn : E.b∈Ioo a (a+1) := by
    rw [←loss.anchor]; exact ⟨aL.trans (lp.trans pb),bq.trans (qr.trans ra)⟩
  have atAnchor : E.a=a := loss.anchor
  obtain ⟨fan⟩ : Nonempty (Slide.SourceFan K E.a E.b) := atAnchor ▸ ruling.fans E.b turn
  obtain ⟨C,W,ρ,_,rp,safe⟩ := split E.toCrossingWindow loss fan
  have left : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds pb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have right : ∀ᶠ u in 𝓝[>] E.b, u∈Ioo E.b E.q :=
    (show ∀ᶠ u in 𝓝[>] E.b, E.b<u from self_mem_nhdsWithin).and ((eventually_lt_nhds bq).filter_mono nhdsWithin_le_nhds)
  have model := C.local_tangle.filter_mono (nhdsWithin_mono _ (show Iio E.b⊆{E.b}ᶜ from fun _ h => ne_of_lt h))
  obtain ⟨s,hs,models,⟨geom,tr⟩,near⟩ := (left.and (model.and (((safe.and C.smoothingCircles_trace).filter_mono nhdsWithin_le_nhds).and
    (physical_crossing_of_spanning_sphere C fan)))).exists
  have eq := geom.2.2 hs.2.ne
  have emb := (C.box s).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model models))
  obtain ⟨sphere⟩ := sphere_of_unknot E C s hs (E.before _ hs) emb (fun e => (tr.1 e).1)
    eq ⟨W,ρ,rp,geom.1,geom.2.1⟩
  obtain ⟨u,hu,compare⟩ := (right.and near).exists
  exact E.after _ hu ((compare sphere).symm.trans (E.before _ hs))

end
end Trefoil.OneHole.Extraction
