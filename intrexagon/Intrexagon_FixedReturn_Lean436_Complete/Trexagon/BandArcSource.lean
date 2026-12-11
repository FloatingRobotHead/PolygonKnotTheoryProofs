import TrexagonCompat
import PhysicalBandSource

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart PlanarBand PlanarBand.Direct
open private lift_split from TameBandApplication
open private physical_tame direct_surgery from PhysicalBandSource
open private compactify compactify_on from TrexagonBandCore
open private sides_swap from PLBandTheorem
noncomputable section

noncomputable def edgeReplacement (K₀ K₁ : Set S) (b : Sq → S) : Set S :=
  ((K₀ ∪ K₁) \ b '' {p : Sq | p.2 = 0 ∨ p.2 = 1}) ∪
    b '' {p : Sq | p.1 = 0 ∨ p.1 = 1}

noncomputable def ArcWithBoundary (b : Sq → S) (D : Set S) : Prop :=
  ∃ a : Time → S, IsEmbedding a ∧ range a = range b ∩ D ∧
    ∀ t, a t ∈ b '' squareRim → t = 0 ∨ t = 1

noncomputable def BandAssertionWith (trace : (Sq → S) → Set S → Prop) : Prop :=
  ∀ (K₀ K₁ : Set S) (b : Sq → S), Disjoint K₀ K₁ → IsEmbedding b →
    range b ∩ K₀ = b '' {p : Sq | p.2 = 0} →
    range b ∩ K₁ = b '' {p : Sq | p.2 = 1} →
    (∃ (T : S ≃ₜ S) (A₀ A₁ : Set Space) (k : Sq → Space),
      SimplePolygon A₀ ∧ SimplePolygon A₁ ∧ BandTriangles.TriangulatedBand k ∧
      T '' K₀ = point '' A₀ ∧ T '' K₁ = point '' A₁ ∧ T ∘ b = point ∘ k) →
    (∃ D : Set S, Nonempty (sphere (0 : Space) 1 ≃ₜ D) ∧ LocallyFlatSurface D ∧ Separates D K₀ K₁) →
    IsotopicUnknot (edgeReplacement K₀ K₁ b) →
    IsotopicUnknot K₀ ∧ IsotopicUnknot K₁ ∧
    ∃ D : Set S, Nonempty (sphere (0 : Space) 1 ≃ₜ D) ∧ LocallyFlatSurface D ∧
      Separates D K₀ K₁ ∧ trace b D

noncomputable def ArcBandTheorem : Prop := BandAssertionWith ArcWithBoundary

private theorem swap_range {X : Type*} (b : Sq → X) : range (b ∘ Prod.swap) = range b := by
  rw [range_comp, Prod.swap_surjective.range_eq,image_univ]

private theorem swap_image {X : Type*} (b : Sq → X) (U : Set Sq) :
    (b ∘ Prod.swap) '' (Prod.swap ⁻¹' U) = b '' U := by
  rw [Set.image_comp,image_preimage_eq _ Prod.swap_surjective]

theorem edgeReplacement_eq (L : Bool → Set S) (b : Sq → S) (eb : IsEmbedding b)
    (att : ∀ i p, b p ∈ L i ↔ p.1 = face i) :
    edgeReplacement (L true) (L false) (b ∘ Prod.swap) =
      ((L false ∪ L true) ∪ b '' squareRim) \ b '' openAttaching := by
  unfold edgeReplacement
  change ((L true ∪ L false) \ (b ∘ Prod.swap) '' (Prod.swap ⁻¹' {p : Sq | p.1 = 0 ∨ p.1 = 1})) ∪
    (b ∘ Prod.swap) '' (Prod.swap ⁻¹' {p : Sq | p.2 = 0 ∨ p.2 = 1}) = _
  rw [swap_image,swap_image]
  ext x
  by_cases on : x ∈ range b
  · obtain ⟨p,rfl⟩ := on
    simp only [mem_union,mem_diff,eb.injective.mem_set_image,mem_setOf_eq,att,face,
      squareRim,openAttaching, Bool.false_eq_true, if_false, if_true]
    tauto
  · have miss (U : Set Sq) : x ∉ b '' U := fun h => on (image_subset_range _ _ h)
    simp [miss,or_comm]

private theorem proper_of_swapped_arc {b : Sq → S} {D : Set S}
    (arc : ArcWithBoundary (b ∘ Prod.swap) D) : ProperArcIntersection b D := by
  obtain ⟨a,ea,covers,ends⟩ := arc
  refine ⟨⟨a,ea.continuous⟩,ea,?_,?_⟩
  · simpa only [swap_range,inter_comm] using! covers
  · rintro t ht₀ ht₁ ⟨p,hp,e⟩
    exact (ends t ⟨p.swap,Or.inl hp,e⟩).elim ht₀ ht₁

noncomputable def EquatorSourceWith (out : Set S → Prop) (trace : (Sq → S) → Set S → Prop) : Prop :=
  ∀ (K₀ K₁ : Set S) (b : Sq → S), Disjoint K₀ K₁ → IsEmbedding b →
    range b ∩ K₀ = b '' {p : Sq | p.2 = 0} →
    range b ∩ K₁ = b '' {p : Sq | p.2 = 1} →
    (∃ (T : S ≃ₜ S) (A₀ A₁ : Set Space) (k : Sq → Space),
      SimplePolygon A₀ ∧ SimplePolygon A₁ ∧ BandTriangles.TriangulatedBand k ∧
      T '' K₀ = point '' A₀ ∧ T '' K₁ = point '' A₁ ∧ T ∘ b = point ∘ k) →
    (∃ D : Set S, (∃ H : S ≃ₜ S, H '' D = equator) ∧ Separates D K₀ K₁) →
    IsotopicUnknot (edgeReplacement K₀ K₁ b) →
    ∃ D, out D ∧ Separates D K₀ K₁ ∧ trace b D

theorem physical_separator {out : Set S → Prop} {trace : (Sq → S) → Set S → Prop}
    (source : SetwiseIntervalStraightening) (band : EquatorSourceWith out trace)
    (J : (ℝ × ℂ) ≃ₜ Space) {K : Set Space} {a : Bool → CircleMap} {i : Bool}
    (s : StandardBandSum K (J ∘ coord) a i) (near : RailNeighborhood K J) :
    ∃ P, out P ∧ Separates P (point '' range (a false)) (point '' range (a true)) ∧ trace ((point ∘ (J ∘ coord)) ∘ Prod.swap) P := by
  let L (e : Bool) := point '' range (a e)
  let B := J ∘ coord
  let b := point ∘ B
  let swap := Homeomorph.prodComm Time Time
  obtain ⟨D,hs⟩ := lift_split L i (Homeomorph.refl Space) (fun e => range (a e)) (fun _ => rfl) s.split
  obtain ⟨apart,eb,attach,T,links,k,poly,tri,sets,rect⟩ := physical_tame source J s near
  have att (e : Bool) : range (b ∘ Prod.swap) ∩ L e = (b ∘ Prod.swap) '' {p : Sq | p.2 = face e} := by
    rw [swap_range,show {p : Sq | p.2 = face e} = Prod.swap ⁻¹' {p : Sq | p.1 = face e} from rfl,swap_image]
    exact attach e
  have original : edgeReplacement (L true) (L false) (b ∘ Prod.swap) = point '' K :=
    (edgeReplacement_eq L b eb ((attaching_iff eb).mpr attach)).trans (direct_surgery s)
  obtain ⟨G,rectangle_eq,polys,_⟩ := polygonal_model_of_setwise (supported_of_setwise_interval source) J s near
  let F := (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv.toAffineMap
  have alternate : BandTriangles.TriangulatedBand (rectangle ∘ Prod.swap) :=
    BandTriangles.triangulated_affine (plane.toAffineMap.comp F)
  have model : ∃ (R : S ≃ₜ S) (A₀ A₁ : Set Space) (m : Sq → Space),
      SimplePolygon A₀ ∧ SimplePolygon A₁ ∧ BandTriangles.TriangulatedBand m ∧
      R '' L true = point '' A₀ ∧ R '' L false = point '' A₁ ∧ R ∘ (b ∘ Prod.swap) = point ∘ m := by
    refine ⟨compactify G,G '' range (a true),G '' range (a false),rectangle ∘ Prod.swap,?_,?_,alternate,?_,?_,?_⟩
    · rw [←range_comp]; apply polygon_of_param (G.isEmbedding.comp (s.circles_embedded true))
      rw [range_comp]; exact polys true
    · rw [←range_comp]; apply polygon_of_param (G.isEmbedding.comp (s.circles_embedded false))
      rw [range_comp]; exact polys false
    · dsimp [L]; rw [image_image,image_image]; exact image_congr (fun x _ => compactify_on G x)
    · dsimp [L]; rw [image_image,image_image]; exact image_congr (fun x _ => compactify_on G x)
    · funext p; change compactify G (point (B p.swap)) = point (rectangle p.swap)
      rw [compactify_on]; exact congrArg point (rectangle_eq p.swap)
  obtain ⟨P,property,separation,arc⟩ := band (L true) (L false) (b ∘ Prod.swap) apart.symm
    (eb.comp swap.isEmbedding) (att true) (att false) model ⟨D,hs.1,sides_swap hs.2⟩
    (original.symm ▸ physical_unknot s.unknot)
  exact ⟨P,property,sides_swap separation,arc⟩

theorem separator_of_band_assertion {trace : (Sq → S) → Set S → Prop}
    (source : SetwiseIntervalStraightening) (band : BandAssertionWith trace)
    (J : (ℝ × ℂ) ≃ₜ Space) {K : Set Space} {a : Bool → CircleMap} {i : Bool}
    (s : StandardBandSum K (J ∘ coord) a i) (near : RailNeighborhood K J) :
    ∃ P, FlatSplitSphere P (fun e => point '' range (a e)) ∧ trace ((point ∘ (J ∘ coord)) ∘ Prod.swap) P := by
  let out := fun D : Set S => Nonempty (sphere (0 : Space) 1 ≃ₜ D) ∧ LocallyFlatSurface D
  have supply : EquatorSourceWith out trace := by
    intro A B b apart emb left right model split unk
    obtain ⟨D,h,sep⟩ := split
    let L : Bool → Set S := fun e => if e then B else A
    have ambient : AmbientSplitSphere D L := ⟨h,sep⟩
    obtain ⟨shape,flat,_⟩ := ambient_split_is_flat ambient
    obtain ⟨_,_,P,ps,pf,sp,tr⟩ := band A B b apart emb left right model ⟨D,shape,flat,sep⟩ unk
    exact ⟨P,⟨ps,pf⟩,sp,tr⟩
  obtain ⟨P,⟨shape,flat⟩,sep,tr⟩ := physical_separator source supply J s near
  exact ⟨P,⟨shape,flat,sep⟩,tr⟩

theorem b07_of_arc_band (source : SetwiseIntervalStraightening) (sc : GeneralisedSchoenflies)
    (band : ArcBandTheorem) : B07SpanSupply := by
  intro J K a i s near
  let L (e : Bool) := point '' range (a e)
  let B := J ∘ coord
  let b := point ∘ B
  obtain ⟨P,split,arc⟩ := separator_of_band_assertion (trace:=ArcWithBoundary) source band J s near
  obtain ⟨⟨R,onto⟩,sides⟩ := (splitSphere_iff sc P L).mpr split
  have which : Separates P (L i) (L (!i)) := by
    cases i
    · exact sides
    · exact sides_swap sides
  obtain ⟨H,first,second,inv⟩ := chart_of_equatorial_separator which
    ((range_nonempty _).image _) ((range_nonempty _).image _) R onto
  have cross := proper_of_swapped_arc arc
  rw [←inv] at cross
  change MapsTo H (point '' range (a i)) _ at first
  change MapsTo H (point '' range (a (!i))) _ at second
  rw [←range_comp] at first second
  obtain ⟨Y,labels,span,_⟩ := span_from_unpointed_sphere pole J s H (r:=2) (by norm_num) first second cross
  exact ⟨Y,2,labels,span⟩

end
end TrexagonTransfer.SourceText.FixedPL
