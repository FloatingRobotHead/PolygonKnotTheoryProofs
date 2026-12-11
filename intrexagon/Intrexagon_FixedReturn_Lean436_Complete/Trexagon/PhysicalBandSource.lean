import TrexagonCompat
import FlatSplittingSphere
import BandTriangulation

namespace TrexagonTransfer.SourceText.FixedPL
open Set Filter Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart PlanarBand PlanarBand.Direct
open private compactify compactify_on from TrexagonBandCore
open private lift_split from TameBandApplication
open private sides_swap from PLBandTheorem
noncomputable section

noncomputable def IsotopicUnknot (K : Set S) : Prop :=
  ∃ H : Time → S ≃ₜ S, Continuous (fun p : Time × S => H p.1 p.2) ∧
    Continuous (fun p : Time × S => (H p.1).symm p.2) ∧ (∀ x, H 0 x = x) ∧
    H 1 '' K = point '' roundCircle

theorem physical_unknot {K : Set Space} (h : IsUnknot K) : IsotopicUnknot (point '' K) := by
  obtain ⟨H,forw,back,_,start,finish⟩ := h.isotopy_in_three_sphere pole
  exact ⟨H,forw,back,start,finish⟩

theorem attaching_iff {L : Bool → Set S} {b : Sq → S} (e : IsEmbedding b) :
    (∀ i p, b p ∈ L i ↔ p.1 = face i) ↔
    (∀ i, range b ∩ L i = b '' {p : Sq | p.1 = face i}) := by
  constructor
  · intro h i
    ext x
    constructor
    · rintro ⟨⟨p,rfl⟩,on⟩
      exact ⟨p,(h i p).mp on,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨mem_range_self _,(h i p).mpr hp⟩
  · intro h i p
    have r : b p ∈ range b ∩ L i ↔ b p ∈ L i := by simp
    rw [←r,h i,e.injective.mem_set_image,mem_setOf_eq]

noncomputable def TameDiagram (L : Bool → Set S) (b : Sq → S) : Prop :=
  Disjoint (L false) (L true) ∧ IsEmbedding b ∧
  (∀ e, range b ∩ L e = b '' {p : Sq | p.1 = face e}) ∧
  ∃ (H : S ≃ₜ S) (K : Bool → Set Space) (k : Sq → Space),
    (∀ e, SimplePolygon (K e)) ∧ BandTriangles.TriangulatedBand k ∧
    (∀ e, H '' L e = point '' K e) ∧ H ∘ b = point ∘ k

noncomputable def IsotopyBandTheorem : Prop :=
  ∀ (L : Bool → Set S) (b : Sq → S), TameDiagram L b →
    (∃ D, FlatSplitSphere D L) →
    IsotopicUnknot (((L false ∪ L true) ∪ b '' squareRim) \ b '' openAttaching) →
    (∀ e, IsotopicUnknot (L e)) ∧
    ∃ D, FlatSplitSphere D L ∧ ∃ u : Time, 0 < u ∧ u < 1 ∧
      range b ∩ D = b '' {p : Sq | p.1 = u}

private theorem direct_surgery {a : Bool → CircleMap} {B : Sq → Space} {K : Set Space} {i : Bool}
    (s : StandardBandSum K B a i) :
    ((point '' range (a false) ∪ point '' range (a true)) ∪ (point ∘ B) '' squareRim) \
      (point ∘ B) '' openAttaching = point '' K := by
  have euclid : ((range (a false) ∪ range (a true)) ∪ B '' squareRim) \ B '' openAttaching = K := by
    rw [←show PlanarBand.bandSum B a = K from s.inverse_surgery,bandSum_edges]
    ext x
    by_cases yes : x ∈ range B
    · obtain ⟨p,rfl⟩ := yes
      simp only [mem_diff,mem_union,mem_range_self,s.short_sides,s.band_embedded.injective.mem_set_image,
        squareRim,openAttaching,mem_setOf_eq,face]
      tauto
    · have miss (D : Set Sq) : x ∉ B '' D := fun h => yes (image_subset_range _ _ h)
      simp [yes,miss]
  rw [←euclid,image_diff (finitePoint_openEmbedding pole).injective,image_union,image_union,
    Set.image_comp,Set.image_comp]

private theorem physical_tame (source : SetwiseIntervalStraightening) (J : (ℝ × ℂ) ≃ₜ Space)
    {K : Set Space} {a : Bool → CircleMap} {i : Bool} (s : StandardBandSum K (J ∘ coord) a i)
    (near : RailNeighborhood K J) : TameDiagram (fun e => point '' range (a e)) (point ∘ (J ∘ coord)) := by
  obtain ⟨G,rect,links,_⟩ := polygonal_model_of_setwise (supported_of_setwise_interval source) J s near
  have ep := finitePoint_openEmbedding pole
  refine ⟨disjoint_image_of_injective ep.injective s.circles_disjoint,ep.isEmbedding.comp s.band_embedded,
    (attaching_iff (ep.isEmbedding.comp s.band_embedded)).mp
      (fun e p => ep.injective.mem_set_image.trans (s.short_sides e p)),compactify G,
    fun e => G '' range (a e),rectangle,?_,?_,?_,?_⟩
  · intro e
    change SimplePolygon (G '' range (a e))
    rw [←range_comp]
    apply polygon_of_param (G.isEmbedding.comp (s.circles_embedded e))
    rw [range_comp]
    exact links e
  · exact BandTriangles.triangulated_affine plane.toAffineMap
  · intro e; rw [image_image,image_image]
    exact image_congr (fun x _ => compactify_on G x)
  · funext p
    change compactify G (point ((J ∘ coord) p)) = point (rectangle p)
    rw [compactify_on,rect]

private theorem one_arc_of_cocore (a : Bool → CircleMap) (B : Sq → Space) (eb : IsEmbedding B)
    (i : Bool) {D : Set S} (split : AmbientSplitSphere D (fun e => point '' range (a e)))
    {u : Time} (lo : 0 < u) (hi : u < 1)
    (cross : range (point ∘ B) ∩ D = (point ∘ B) '' {p : Sq | p.1 = u}) : OneArcSphere a B i := by
  obtain ⟨⟨R,onto⟩,sides⟩ := split
  have which : Separates D (point '' range (a i)) (point '' range (a (!i))) := by
    cases i
    · exact sides
    · exact sides_swap sides
  obtain ⟨W,first,second,inv⟩ := chart_of_equatorial_separator which
    ((range_nonempty _).image _) ((range_nonempty _).image _) R onto
  have em := (finitePoint_openEmbedding pole).isEmbedding.comp eb
  have eq (p : Sq) : (point ∘ B) p ∈ D ↔ p.1=u := by
    have h : (point ∘ B) p ∈ range (point ∘ B) ∩ D ↔ (point ∘ B) p ∈ D := by simp
    rw [←h,cross,em.injective.mem_set_image,mem_setOf_eq]
  refine ⟨W,2,by norm_num,?_,?_,?_⟩
  · simpa only [range_comp] using! first
  · simpa only [range_comp] using! second
  · apply intersection_of_crossing em
    let c (t : Time) : Sq := (u,t)
    have ec : IsEmbedding c := ((continuous_const.prodMk continuous_id).isClosedEmbedding
      (fun _ _ h => congrArg Prod.snd h)).isEmbedding
    refine ⟨c,ec,?_,?_⟩
    · rw [inv]
      ext p
      change (∃ t : Time, (u,t)=p) ↔ (point ∘ B) p ∈ D
      rw [eq]
      exact ⟨fun ⟨t,h⟩ => (congrArg Prod.fst h).symm,fun h => ⟨p.2,Prod.ext h.symm rfl⟩⟩
    · intro t
      change (0<u ∧ u<1 ∧ 0<t ∧ t<1) ↔ t≠0 ∧ t≠1
      exact ⟨fun h => ⟨h.2.2.1.ne',h.2.2.2.ne⟩,fun h =>
        ⟨lo,hi,lt_of_le_of_ne bot_le h.1.symm,lt_of_le_of_ne le_top h.2⟩⟩

theorem b07_of_physical_band (source : SetwiseIntervalStraightening) (sc : GeneralisedSchoenflies)
    (band : IsotopyBandTheorem) : B07SpanSupply := by
  intro J K a i s near
  let L (e : Bool) := point '' range (a e)
  let B := J ∘ coord
  obtain ⟨D,hs⟩ := lift_split L i (Homeomorph.refl Space) (fun e => range (a e)) (fun _ => rfl) s.split
  have unk : IsotopicUnknot (((L false ∪ L true) ∪ (point ∘ B) '' squareRim) \
      (point ∘ B) '' openAttaching) := (direct_surgery s).symm ▸ physical_unknot s.unknot
  obtain ⟨_,P,flat,u,lo,hi,axis⟩ := band L (point ∘ B) (physical_tame source J s near)
    ⟨D,ambient_split_is_flat hs⟩ unk
  obtain ⟨H,q,positive,ins,out,hit⟩ := one_arc_of_cocore a B s.band_embedded i
    ((splitSphere_iff sc P L).mpr flat) lo hi axis
  rw [←range_comp] at ins out
  obtain ⟨Y,labels,span,_⟩ := span_from_unpointed_sphere pole J s H positive ins out hit
  exact ⟨Y,q,labels,span⟩

end
end TrexagonTransfer.SourceText.FixedPL
