import TrexagonCompat
import CategoryTransfer

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
open scoped OnePoint
noncomputable section

local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

abbrev ModelSphere := sphere (0 : Space) 2

noncomputable def squareBandSum (K : Bool → Set Space) : Set Space :=
  ((K false ∪ K true) \ range rectangle) ∪ rectangle '' {p | p.2=0 ∨ p.2=1}

noncomputable def FlatSurfaceIn {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ F : U ≃ₜ Space, ∀ u : U, u.val ∈ D ↔ (F u) 2 = 0

noncomputable def PLBandTheorem : Prop :=
  ∀ K : Bool → Set Space, (∀ e, SimplePolygon (K e)) → Disjoint (K false) (K true) →
    (∀ e p, rectangle p ∈ K e ↔ p.1=face e) → PolyhedralSplit (K false) (K true) →
    PolyhedralDiskBoundary (squareBandSum K) →
    ∃ D : Set CompactifiedSpace, Nonempty (ModelSphere ≃ₜ D) ∧ FlatSurfaceIn D ∧
      OpenSides D (inSpace '' K false) (inSpace '' K true) ∧
      SingleProperArc (inSpace ∘ rectangle) D

private theorem flat_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {D : Set X} (flat : FlatSurfaceIn D) : FlatSurfaceIn (H '' D) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,op,here,F,good⟩ := flat x hx
  refine ⟨H '' U,H.isOpenMap U op,mem_image_of_mem H here,((H.image U).symm.trans F),?_⟩
  intro u
  have q := good ((H.image U).symm u)
  have eq : H (((H.image U).symm u).val) = u.val := H.apply_symm_apply _
  calc u.val ∈ H '' D ↔ H (((H.image U).symm u).val) ∈ H '' D := by rw [eq]
       _ ↔ ((H.image U).symm u).val ∈ D := H.injective.mem_set_image
       _ ↔ _ := q

private theorem sides_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {D A B : Set X} (s : OpenSides D A B) : OpenSides (H '' D) (H '' A) (H '' B) := by
  obtain ⟨U,V,ou,ov,dis,cover,a,b⟩ := s
  exact ⟨H '' U,H '' V,H.isOpenMap U ou,H.isOpenMap V ov,disjoint_image_of_injective H.injective dis,
    (image_union ..).symm.trans ((congrArg (Set.image H) cover).trans (H.image_compl _)),image_mono a,image_mono b⟩

private theorem sides_swap {X : Type*} [TopologicalSpace X] {D A B : Set X}
    (s : OpenSides D A B) : OpenSides D B A := by
  obtain ⟨U,V,ou,ov,dis,cover,a,b⟩ := s
  exact ⟨V,U,ov,ou,dis.symm,(union_comm ..).trans cover,b,a⟩

private theorem split_swap {A B : Set Space} (s : PolyhedralSplit A B) : PolyhedralSplit B A := by
  obtain ⟨D,r,hr,poly,shape,op⟩ := s
  exact ⟨D,r,hr,poly,shape,sides_swap op⟩

private noncomputable def equatorialModel : ModelSphere ≃ₜ equator :=
  let j := finitePoint pole
  let emb := (finitePoint_openEmbedding pole).isEmbedding.comp
    (IsEmbedding.subtypeVal (p := fun x : Space => x ∈ ModelSphere))
  emb.toHomeomorph.trans (Homeomorph.setCongr (by
    change range (j ∘ ((↑) : ModelSphere → Space)) = equator
    rw [range_comp,Subtype.range_coe,←hemisphere_models.2.2]))

private theorem chart_from_PL_conclusion (sc : Schoenflies) (a : Bool → CircleMap) (i : Bool)
    (D : Set CompactifiedSpace) (shape : Nonempty (ModelSphere ≃ₜ D)) (flat : FlatSurfaceIn D)
    (sides : OpenSides D (inSpace '' range (a false)) (inSpace '' range (a true)))
    (arc : SingleProperArc (inSpace ∘ rectangle) D) (eb : IsEmbedding rectangle) :
    OneArcSphere a rectangle i := by
  let Q := compactificationToSphere pole
  let flat' : LocallyFlatSurface (Q '' D) := flat_image Q flat
  have shape' : Nonempty (equator ≃ₜ (Q '' D)) := ⟨(equatorialModel.symm.trans shape.some).trans (Q.image D)⟩
  have labels : OpenSides D (inSpace '' range (a i)) (inSpace '' range (a (!i))) := by
    cases i
    · exact sides
    · exact sides_swap sides
  have sep := sides_image Q labels
  rw [image_image,image_image] at sep
  obtain ⟨R,onto⟩ := sc _ shape' flat'
  have back : R.symm '' (Q '' D) = equator := by rw [←onto,image_image]; simp
  obtain ⟨W,left,right,eq⟩ := chart_of_equatorial_separator (show Separates _ _ _ from sep)
    ((range_nonempty (a i)).image _) ((range_nonempty (a (!i))).image _) R.symm back
  have localArc : SingleProperArc (finitePoint pole ∘ rectangle) (Q '' D) := by
    obtain ⟨c,emb,whole,proper⟩ := arc
    refine ⟨c,emb,whole.trans ?_,proper⟩
    ext p
    exact Q.injective.mem_set_image.symm
  exact ⟨W,2,by norm_num,left,right,eq.symm ▸
    intersection_of_crossing ((finitePoint_openEmbedding pole).isEmbedding.comp eb) localArc⟩

theorem b07_from_PL_literature (intv : LocalIntervalStraightening) (moise : MoiseApproximation)
    (harrold : HarroldDisk) (band : PLBandTheorem) (sc : Schoenflies) : B07SpanSupply := by
  intro J S a i s near
  obtain ⟨G,Xsquare,components,sumSegs⟩ := polygonal_model intv J s near
  let A (e : Bool) := G ∘ a e
  let K (e : Bool) := range (A e)
  let B := J ∘ coord
  have affine : G ∘ B = rectangle := funext Xsquare
  have em (e) : IsEmbedding (A e) := G.isEmbedding.comp (s.circles_embedded e)
  have loops (e) : SimplePolygon (K e) := polygon_of_param (em e) (by
    simpa only [A,range_comp] using! components e)
  have apart : Disjoint (K false) (K true) := by
    simpa [K,A,range_comp] using! disjoint_image_of_injective G.injective s.circles_disjoint
  have attach (e p) : rectangle p ∈ K e ↔ p.1=face e := by
    rw [←Xsquare]
    simpa [K,A,range_comp] using! s.short_sides e p
  have surgery : squareBandSum K = G '' S := by
    calc squareBandSum K = bandSum (G ∘ B) A := by
           rw [bandSum_edges,affine]; rfl
         _ = G '' bandSum B a := by
           simp only [bandSum_edges,A,range_comp,image_union,image_diff G.injective,image_comp]
         _ = G '' S := congrArg (Set.image G) s.inverse_surgery
  obtain ⟨W,r,rp,inside,outside⟩ := s.split
  have topoSplit : SphereSeparated (K i) (K (!i)) := by
    refine ⟨G.symm.trans W,r,rp,?_,?_⟩ <;> rintro _ ⟨t,rfl⟩
    · simpa [A] using! inside (mem_range_self t)
    · simpa [A] using! outside (mem_range_self t)
  have compact (e) : IsCompact (K e) := isCompact_range (em e).continuous
  have plSplit := split_to_polyhedral moise (compact i) (compact (!i)) topoSplit
  have firstSplit : PolyhedralSplit (K false) (K true) := by
    cases i
    · exact plSplit
    · exact split_swap plSplit
  obtain ⟨U,_,_,_,unk⟩ := s.unknot
  change (U 1) '' S = roundCircle at unk
  have round : (G.symm.trans (U 1)) '' squareBandSum K = roundCircle := by
    rw [surgery,image_image]; simpa using! unk
  have disk := disk_to_polyhedral harrold (surgery.symm ▸ sumSegs) _ round
  obtain ⟨D,shape,flat,sides,arc⟩ := band K loops apart attach firstSplit disk
  have eb : IsEmbedding rectangle := affine ▸ G.isEmbedding.comp s.band_embedded
  have onBand := chart_from_PL_conclusion sc A i D shape flat sides arc eb
  rw [←affine] at onBand
  obtain ⟨H,q,positive,ins,out,hit⟩ := pull_one_arc_sphere G a B i onBand
  rw [←range_comp] at ins out
  obtain ⟨Y,labels,span,_⟩ := span_from_unpointed_sphere pole J s H positive ins out hit
  exact ⟨Y,q,labels,span⟩

theorem theorem_one_from_PL_literature (intv : LocalIntervalStraightening) (moise : MoiseApproximation)
    (harrold : HarroldDisk) (band : PLBandTheorem) (sc : Schoenflies) : Manuscript.ManuscriptClaim :=
  manuscript_of_B07 (b07_from_PL_literature intv moise harrold band sc)

end
end TrexagonTransfer.PlanarBand.Direct
