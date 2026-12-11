import TrexagonCompat
import MarkedChordEvent

namespace Trefoil.Tangle
open Set Filter
open scoped Topology
noncomputable section

private theorem compare_images {U V W : Set Space} {F G : Space ≃ₜ Space}
    (f : F '' U=V) (g : G '' U=W) : F.symm.trans G '' V = W := by
  rw [←f,image_image]
  simpa using! g

private theorem CarriesChordExterior.compare
    {F G : Space ≃ₜ Space} {A B C D X Y : Space} {l r k n u v : ℝ}
    (f : CarriesChordExterior F A B C D l r k n)
    (g : CarriesChordExterior G A B X Y l r u v) :
    CarriesChordExterior (F.symm.trans G) C D X Y k n u v := by
  refine ⟨?_,?_,compare_images f.2.2.1 g.2.2.1,compare_images f.2.2.2 g.2.2.2⟩
  · change G (F.symm _)=_; rw [←f.1,F.symm_apply_apply,g.1]
  · change G (F.symm _)=_; rw [←f.2.1,F.symm_apply_apply,g.2.1]

noncomputable def MarkedCrossingChart.ExteriorIsotopy {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (s t : ℝ) : Prop :=
  ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
    (∀ u x, x∈spectatorEdges E.D C.i → H u x=x) ∧
    H 1 '' (K.curve '' E.D.retainedParams s)=K.curve '' E.D.retainedParams t ∧
    CarriesChordExterior (H 1) (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (C.v+C.shift s-C.radius) (C.v+C.shift s+C.radius) (C.v+C.shift t-C.radius) (C.v+C.shift t+C.radius) ∧
    CarriesChordExterior (H 1) (K.curve E.a) (K.curve s) (K.curve E.a) (K.curve t)
      ((C.w-C.radius)/C.scale s) ((C.w+C.radius)/C.scale s) ((C.w-C.radius)/C.scale t) ((C.w+C.radius)/C.scale t)

theorem MarkedCrossingChart.common_exterior {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝 E.b, ∀ᶠ t in 𝓝 E.b, C.ExteriorIsotopy s t := by
  filter_upwards [C.exterior] with s f
  filter_upwards [C.exterior] with t g
  obtain ⟨F,cf,ci,zf,fixF,sourceF,secF,retF⟩ := f
  obtain ⟨G,cg,cj,zg,fixG,sourceG,secG,retG⟩ := g
  refine ⟨fun u => (F u).symm.trans (G u),cg.comp (continuous_fst.prodMk ci),
    cf.comp (continuous_fst.prodMk cj),?_,?_,compare_images sourceF sourceG,secF.compare secG,retF.compare retG⟩
  · intro x; change G 0 ((F 0).symm x)=x; rw [zg]
    apply (F 0).injective; rw [Homeomorph.apply_symm_apply,zf]
  · intro u x hx; change G u ((F u).symm x)=x
    have eq : (F u).symm x=x := by apply (F u).injective; rw [Homeomorph.apply_symm_apply,fixF u x hx]
    rw [eq,fixG u x hx]

theorem knotted_marked_crossing {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve)) :
    ∃ E : OneHole.Event K, Nonempty (MarkedCrossingChart E.toCrossingWindow) := by
  obtain ⟨bad,fin,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K (nonplanar_of_knotted K knotted))
  obtain ⟨a,L,R,D,b,p,q,ha,away,exposed,aL,Lp,pb,bq,qR,Ra,ev,iso,yes,no,cross⟩ :=
    knotted_has_ordinary_transition_at_exposed_anchor K knotted bad fin.countable
  let E : OneHole.Event K := ⟨a,L,R,b,p,q,D,ha,⟨aL,Lp,pb,bq,qR,Ra⟩,ev,iso,yes,no,cross⟩
  have turn : b∈Ioo a (a+1) := ⟨aL.trans (Lp.trans pb),bq.trans (qR.trans Ra)⟩
  have jet : oddRadialJet K a b := by
    by_cases tan : endpointTangent K a b
    · exact jets a ha away b turn tan
    · exact Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K ha turn) tan
  obtain ⟨F⟩ := Slide.sourceFan_exists K ha turn exposed jet
  exact ⟨E,marked_crossing_chart E.toCrossingWindow F⟩

theorem common_exterior_and_twist_at_loss {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve)) :
    ∃ (E : OneHole.Event K) (C : MarkedCrossingChart E.toCrossingWindow) (s t : ℝ),
      s∈Ioo E.p E.b ∧ t∈Ioo E.b E.q ∧ IsUnknot (E.D.family s) ∧ ¬IsUnknot (E.D.family t) ∧
      C.ExteriorIsotopy s t ∧
      ∃ L : C(Time,ℂ), L 0=0 ∧ L 1=2 * Real.pi * Complex.I ∧
        ∀ z u : Time, Complex.exp (L z)*(chordBand (C.height s) (z,u)).2=(chordBand (C.height t) (z,u)).2 := by
  obtain ⟨E,⟨M⟩⟩ := knotted_marked_crossing knotted
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have hsmall : ∀ᶠ s in 𝓝 E.b, |M.height s|<1/4 :=
    M.height.continuous.abs.continuousAt.eventually_lt_const (by change |M.height E.b|<1/4; rw [M.atEvent.1,abs_zero]; norm_num)
  have lo := M.local_tangle.filter_mono (nhdsWithin_mono _ (show Iio E.b ⊆ {E.b}ᶜ from fun _ ht => ht.ne))
  have hi := M.local_tangle.filter_mono (nhdsWithin_mono _ (show Ioi E.b ⊆ {E.b}ᶜ from fun _ ht => ht.ne'))
  have lt : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds pb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have gt : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and ((eventually_lt_nhds bq).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,mm,low,sm,small⟩ := ((M.common_exterior.filter_mono nhdsWithin_le_nhds).and
    (lt.and (lo.and (hsmall.filter_mono nhdsWithin_le_nhds)))).exists
  obtain ⟨t,ex,high,tm,tiny⟩ := ((mm.filter_mono nhdsWithin_le_nhds).and
    (gt.and (hi.and (hsmall.filter_mono nhdsWithin_le_nhds)))).exists
  exact ⟨E,M,s,t,low,high,E.before s low,E.after t high,ex,
    actual_band_full_twist small tiny (by simpa [not_lt_of_ge low.2.le] using! sm)
      (by simpa [high.1] using! tm)⟩

end
end Trefoil.Tangle
