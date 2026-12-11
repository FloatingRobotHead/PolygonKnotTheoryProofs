import TrexagonCompat
import BandArcBoundary
import RailIntervalCrossing

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart PlanarBand PlanarBand.Direct
open private sides_swap from PLBandTheorem
noncomputable section

noncomputable def ConnectedEdgeBandTheorem : Prop :=
  BandAssertionWith (fun b D => SingleBandArc b D ∧ IsPreconnected {t : Time | b (0,t) ∈ D})

theorem edge_meets_separator {D K₀ K₁ : Set S} (sep : Separates D K₀ K₁)
    (g : Time → S) (cg : Continuous g) (g₀ : g 0 ∈ K₀) (g₁ : g 1 ∈ K₁) :
    ∃ t, g t ∈ D := by
  obtain ⟨U,V,u,v,disj,cover,first,last⟩ := sep
  by_contra! missed
  have whole : (univ : Set Time) ⊆ (g ⁻¹' U) ∪ (g ⁻¹' V) := by
    intro t _
    have h : g t ∈ Dᶜ := missed t
    rwa [←cover] at h
  obtain ⟨t,_,ht,hv⟩ := isPreconnected_univ _ _ (u.preimage cg) (v.preimage cg) whole
    ⟨0,mem_univ _,first g₀⟩ ⟨1,mem_univ _,last g₁⟩
  exact disjoint_left.mp disj ht hv

theorem connectedEdgeBand_of_arcBand (old : ArcBandTheorem) : ConnectedEdgeBandTheorem := by
  intro K₀ K₁ b apart eb att₀ att₁ model split unk
  obtain ⟨k₀,k₁,D,shape,flat,sep,a,ea,trace,ends⟩ := old K₀ K₁ b apart eb att₀ att₁ model split unk
  refine ⟨k₀,k₁,D,shape,flat,sep,⟨ea.toHomeomorph.trans (Homeomorph.setCongr trace)⟩,?_⟩
  have bot (x : Time) : b (x,0) ∈ K₀ := ((att₀.symm ▸
    (show b (x,0) ∈ b '' {p : Sq | p.2 = 0} from ⟨_,rfl,rfl⟩)) : b (x,0) ∈ range b ∩ K₀).2
  have top (x : Time) : b (x,1) ∈ K₁ := ((att₁.symm ▸
    (show b (x,1) ∈ b '' {p : Sq | p.2 = 1} from ⟨_,rfl,rfl⟩)) : b (x,1) ∈ range b ∩ K₁).2
  obtain ⟨v,on₁⟩ := edge_meets_separator sep (fun t => b (1,t))
    (eb.continuous.comp (continuous_const.prodMk continuous_id)) (bot _) (top _)
  have endpoint {x t : Time} (on : b (x,t) ∈ D) (edge : x=0 ∨ x=1) :
      ∃ u : Time, (u=0 ∨ u=1) ∧ a u = b (x,t) := by
    obtain ⟨u,hu⟩ := trace.ge ⟨mem_range_self _,on⟩
    exact ⟨u,ends u ⟨(x,t),Or.inl edge,hu.symm⟩,hu⟩
  obtain ⟨w,wend,hw⟩ := endpoint on₁ (.inr rfl)
  apply Set.Subsingleton.isPreconnected
  intro s hs t ht
  obtain ⟨i,hi,ei⟩ := endpoint hs (.inl rfl)
  obtain ⟨j,hj,ej⟩ := endpoint ht (.inl rfl)
  have away {n z : Time} (h : a n = b (0,z)) : n ≠ w := by
    rintro rfl
    exact zero_ne_one (congrArg Prod.fst (eb.injective (h.symm.trans hw)))
  have wi := away ei
  have wj := away ej
  have same : i = j := by
    rcases wend with h | h
    · have ni : i ≠ 0 := fun hi => wi (hi.trans h.symm)
      have nj : j ≠ 0 := fun hj => wj (hj.trans h.symm)
      exact (hi.resolve_left ni).trans (hj.resolve_left nj).symm
    · have ni : i ≠ 1 := fun hi => wi (hi.trans h.symm)
      have nj : j ≠ 1 := fun hj => wj (hj.trans h.symm)
      exact (hi.resolve_right ni).trans (hj.resolve_right nj).symm
  exact congrArg Prod.snd (eb.injective (ei.symm.trans ((congrArg a same).trans ej)))

theorem b07_of_connected_edge_band (source : SetwiseIntervalStraightening) (sc : GeneralisedSchoenflies)
    (band : ConnectedEdgeBandTheorem) : B07SpanSupply := by
  intro J K a i s near
  let L (e : Bool) := point '' range (a e)
  let B := J ∘ coord
  obtain ⟨P,split,_,edge⟩ := separator_of_band_assertion
    (trace:=fun b D => SingleBandArc b D ∧ IsPreconnected {t : Time | b (0,t) ∈ D}) source band J s near
  obtain ⟨⟨R,onto⟩,sides⟩ := (splitSphere_iff sc P L).mpr split
  have which : Separates P (L i) (L (!i)) := by
    cases i
    · exact sides
    · exact sides_swap sides
  obtain ⟨H,first,second,inv⟩ := chart_of_equatorial_separator which
    ((range_nonempty _).image _) ((range_nonempty _).image _) R onto
  change MapsTo H (point '' range (a i)) _ at first
  change MapsTo H (point '' range (a (!i))) _ at second
  rw [←range_comp] at first second
  obtain ⟨W,labels,hits,_⟩ := chart_from_unpointed_sphere pole J s H (r:=2) (by norm_num) first second
  apply span_of_connected_edge J s W (r:=2) (by norm_num) labels
  have eq : {t : Time | W (J (coord (t,0))) ∈ sphere 0 2} =
      {t : Time | point (B (t,0)) ∈ P} := by
    ext t
    change W (B (t,0)) ∈ sphere 0 2 ↔ _
    rw [←inv]
    exact hits (t,0)
  exact eq ▸ edge

end
end TrexagonTransfer.SourceText.FixedPL
