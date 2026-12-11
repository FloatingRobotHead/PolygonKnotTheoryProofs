import TrexagonCompat
import Trefoil.FavorableFocalInversion
import Trefoil.FavorableFocalSpectators

namespace Trefoil.OneHole.Extraction.RegressionHit
open Set Filter Cone FocusCases OneHole PhysicalWall Tangle
open scoped Topology
open private nonzero_of_model from Trefoil.IsolatedBandSphere
open private inverted_of_unaligned from PhysicalWallTransition
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem retained_alignment (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (site : G.u∈physicalSites K a t) (nh : ¬HasTrefoilHexagon K) :
    Aligned (source K a t) (axis K a t) := by
  let J := affineKnot K G.chordFrame
  obtain ⟨p,hp,hit⟩ := site.2
  have same : p=G.z := by
    have h := congrArg G.chordFrame (hit.symm.trans G.onLine)
    rw [G.chordFrame_edge,G.chordFrame_edge] at h
    exact congrArg (fun v : Space => v 0) h
  subst p
  obtain ⟨⟨F⟩,⟨A⟩,lateral⟩ := G.chordFrame_germs D
  have term : J.curve t=toSpace (1,0,0) := by simpa [J,edge] using! G.chordFrame_edge 1
  obtain ⟨T⟩ := lateral t 1 term hp.2.ne'
  have no : ¬HasTrefoilHexagon J := fun h => nh ((hasTrefoilHexagon_affine_iff _ _).mp h)
  have coord {s x : ℝ} (atS : K.curve s=edge (K.curve a) (K.curve t) x) :
      J.curve s=toSpace (x,0,0) := (congrArg G.chordFrame atS).trans (G.chordFrame_edge x)
  have side {s x : ℝ} (hs : s∈Ioo a t) (hx : x∈Ioo (0:ℝ) 1)
      (point : J.curve s=toSpace (x,0,0)) :
      (s<G.u → x<G.z) ∧ (G.u<s → G.z<x) ∧ (s=G.u → x=G.z) := by
    have samePoint (eq : x=G.z) : J.curve s=J.curve G.u := point.trans (eq ▸ F.at_rail.symm)
    refine ⟨?_,?_,?_⟩
    · intro before
      rcases lt_trichotomy x G.z with l|e|r
      · exact l
      · exact False.elim (curve_distinct_short J before (by linarith [site.1.2,hs.1,ht.2]) (samePoint e).symm)
      · obtain ⟨L⟩ := lateral s x point r.ne'
        exact False.elim (no (focal_interior_inversion_lower_any hp.1 r hx.2
          hs.1 before site.1.2 ht.2 A L F T))
    · intro after
      rcases lt_trichotomy x G.z with l|e|r
      · obtain ⟨L⟩ := lateral s x point l.ne
        exact False.elim (no (focal_interior_inversion_any hx.1 l hp.2
          site.1.1 after hs.2 ht.2 A F L T))
      · exact False.elim (curve_distinct_short J after (by linarith [site.1.1,hs.2,ht.2]) (samePoint e))
      · exact r
    · rintro rfl
      exact congrArg (fun v : Space => v 0) (point.symm.trans F.at_rail)
  by_contra bad
  obtain ⟨s,r,x,y,as',sr,rt,x0,xy,y1,originalR,originalS⟩ :=
    alternating_quadrisecant ha ht (inverted_of_unaligned (sub_ne_zero.mpr D.distinct.symm) bad)
  have atR := coord originalR
  have atS := coord originalS
  have hS := side ⟨as',sr.trans rt⟩ ⟨x0.trans xy,y1⟩ atS
  have hR := side ⟨as'.trans sr,rt⟩ ⟨x0,xy.trans y1⟩ atR
  rcases lt_trichotomy r G.u with before|same|after
  · have yp := hS.1 (sr.trans before)
    obtain ⟨B⟩ := lateral r x atR (xy.trans yp).ne
    obtain ⟨C⟩ := lateral s y atS yp.ne
    exact no (focal_endpoint_inversion x0 xy yp as' sr before (site.1.2.trans ht.2) A C B F)
  · have xp := hR.2.2 same
    have yp := hS.1 (sr.trans_eq same)
    linarith
  · have px := hR.2.1 after
    have cs : G.u<s := by
      rcases lt_trichotomy s G.u with before|e|p
      · linarith [hS.1 before]
      · linarith [hS.2.2 e]
      · exact p
    obtain ⟨B⟩ := lateral r x atR px.ne'
    obtain ⟨C⟩ := lateral s y atS (px.trans xy).ne'
    exact no (focal_initial_endpoint_inversion px xy y1 cs sr rt
      (by linarith [site.1.1,ht.2]) F C B T)

theorem classified_moving_focus_physical_split
    (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (ha : a∈Ico (0:ℝ) 1) (ex : Exposed K a) (good : GoodPlaneAnchor K a)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (loss : LossAtAllScales K a t i) : RecurringSplitLoss K a t := by
  rcases G.recurring_split_or_favorable_inversion ha ex good kn nh loss with done|⟨site,_,_,inv⟩
  · exact done
  · have aligned := G.retained_alignment D ha loss.in_source_turn site nh
    exact recurring_of_aligned D ha ex good kn nh loss aligned

noncomputable def OrdinarySplitDiskSupply (K : AnalyticKnot) : Prop :=
  ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow), ∀ᶠ s in 𝓝[<] E.b,
    s∈Ioo E.p E.b → IsUnknot (E.D.family s) →
    Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
    (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
    bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
      range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
    SphereSeparated (range (C.smoothingCircle s true)) (range (C.smoothingCircle s false)) →
    C.HasCleanDisk s

theorem no_recurring_split_loss_of_ordinary_disk (ex : Exposed K a)
    (disks : OrdinarySplitDiskSupply K) : ¬RecurringSplitLoss K a t := by
  rintro ⟨j,_,sweeps⟩
  obtain ⟨E,C,loc,_,_,⟨Q,r,rp,ins,out⟩,_⟩ := sweeps 1 one_pos
  have hb : E.b∈Ioo E.a (E.a+1) := ⟨E.times.1.trans (E.times.2.1.trans E.times.2.2.1),
    E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)⟩
  have exposed : Exposed K E.a := (show E.a=a from loc.anchor).symm ▸ ex
  obtain ⟨fan⟩ := Slide.sourceFan_exists K E.anchor hb exposed
    (Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K E.anchor hb) (event_nontangent E))
  obtain ⟨U,nearU,compare⟩ := physical_crossing_of_clean_disk_on_either_side C fan
  have left : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds E.times.2.2.1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have right : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds E.times.2.2.2.1).filter_mono nhdsWithin_le_nhds)
  have lm : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono E.b (show Iio E.b⊆{E.b}ᶜ from fun _ h => ne_of_lt h)
  have rm : 𝓝[>] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono E.b (show Ioi E.b⊆{E.b}ᶜ from fun _ h => ne_of_gt h)
  have safe := C.fixed_sphere_near_event_label true Q r ins out
  have leftMember : ∀ᶠ s in 𝓝[<] E.b, s∈U := lm nearU
  have rightMember : ∀ᶠ s in 𝓝[>] E.b, s∈U := rm nearU
  obtain ⟨s,hs,member,ms,supply,geom,tr⟩ := (left.and
    (leftMember.and ((C.local_tangle.filter_mono lm).and
      ((disks E C).and ((safe.and C.smoothingCircles_trace).filter_mono nhdsWithin_le_nhds))))).exists
  have emb := (C.box s).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model ms))
  have disk := supply hs (E.before s hs) emb (fun e => (tr.1 e).1)
    (by simpa only [(tr.1 false).2,(tr.1 true).2] using! geom.2.2 hs.2.ne)
    ⟨Q,r,rp,by simpa only [(tr.1 true).2] using! geom.1,by simpa only [(tr.1 false).2] using! geom.2.1⟩
  obtain ⟨u,hu,um⟩ := (right.and rightMember).exists
  exact E.after u hu ((compare s member hs.2 u um hu.1 (.inl disk)).symm.trans (E.before s hs))

theorem trefoil_of_classified_moving_focus_and_ordinary_disk (D : ContactRuling K a t)
    (G : RegressionHit D.tracking) (ha : a∈Ico (0:ℝ) 1) (ex : Exposed K a)
    (good : GoodPlaneAnchor K a) (kn : ¬IsUnknot (range K.curve))
    (loss : LossAtAllScales K a t i) (disks : OrdinarySplitDiskSupply K) : HasTrefoilHexagon K := by
  by_contra nh
  exact no_recurring_split_loss_of_ordinary_disk ex disks
    (G.classified_moving_focus_physical_split D ha ex good kn nh loss)

end
end Trefoil.OneHole.Extraction.RegressionHit
