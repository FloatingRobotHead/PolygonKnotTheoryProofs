import TrexagonCompat
import FixedPLSphere
import SourceGraph

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart PlanarBand PlanarBand.Direct
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

open private sourceSquare embedded_sourceSquare pl_sourceSquare same_surgery from PublishedBand
open private split_swap sides_swap sides_image from PLBandTheorem
open private pull_back_standard compactify compactify_on from TrexagonBandCore

private theorem shrink {D : Set Space} (h : IsCompact D) :
    ∃ T : Space ≃L[ℝ] Space, MapsTo T D solidCube := by
  obtain ⟨M,bound⟩ := (h.image (continuous_norm.comp coordinateMap.continuous)).bddAbove
  let R := max 1 M
  have pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T := (LinearEquiv.smulOfNeZero ℝ Space R⁻¹ (inv_ne_zero pos.ne')).toContinuousLinearEquiv
  refine ⟨T,?_⟩
  intro x hx
  change ‖coordinateMap (R⁻¹ • x)‖ ≤ 4
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
  have upper := (bound (mem_image_of_mem _ hx)).trans (le_max_right 1 M)
  change ‖coordinateMap x‖ ≤ R at upper
  linarith

private theorem make_arc (sch : ScharlemannInMiyazaki) (alex : AlexanderInBrown) (A : Bool → CircleMap) (i : Bool)
    (K : Bool → Set Space) (eqK : ∀ e, K e = range (A e))
    (loops : ∀ e, SimplePolygon (K e)) (apart : Disjoint (K false) (K true))
    (attach : ∀ e p, sourceSquare p ∈ K e ↔ p.2=face e)
    (split : PolyhedralSplit (K false) (K true)) (disk : PolyhedralDiskBoundary (squareBandSum K)) :
    OneArcSphere A rectangle i := by
  obtain ⟨P,r,pr,poly,⟨shape⟩,sep⟩ := split
  obtain ⟨f,ef,edge,tri⟩ := disk
  have cK (e) : IsCompact (K e) := by
    obtain ⟨a,emb,hit⟩ := (loops e).2
    exact hit ▸ isCompact_range emb.continuous
  have cP : IsCompact P := by
    haveI : CompactSpace (sphere (0 : Coordinates) r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    haveI : CompactSpace P := isCompact_univ_iff.mp (by simpa only [image_univ,shape.surjective.range_eq] using! (isCompact_univ.image shape.continuous))
    exact isCompact_iff_compactSpace.mpr inferInstance
  let all := (K false ∪ K true) ∪ (P ∪ range f) ∪ range sourceSquare
  have ca : IsCompact all := ((cK false).union (cK true)).union (cP.union (isCompact_range ef.continuous)) |>.union (isCompact_range embedded_sourceSquare.continuous)
  obtain ⟨T,small⟩ := shrink ca
  let φ := point ∘ T
  have em : IsEmbedding φ := (finitePoint_openEmbedding pole).isEmbedding.comp T.toHomeomorph.isEmbedding
  let L (e : Bool) := φ '' K e
  let b := φ ∘ sourceSquare
  have liftSet (D : Set Space) (sub : D ⊆ all) (pl : Polyhedral D ∨ FiniteTriangles D) :
      Carrier (φ '' D) :=
    Carrier.patch false D T.toLinearMap.toAffineMap pl (fun _ hx => small (sub hx))
  have bd : Band L b := by
    refine ⟨?_,disjoint_image_of_injective em.injective apart,?_,em.comp embedded_sourceSquare,?_⟩
    · intro e
      obtain ⟨segs,a,ea,ra⟩ := loops e
      refine ⟨liftSet _ ?_ (.inl segs.polyhedral),φ ∘ a,em.comp ea,by rw [range_comp,ra]⟩
      intro x hx
      cases e
      · exact .inl (.inl (.inl hx))
      · exact .inl (.inl (.inr hx))
    · obtain ⟨n,C,A,pc,cover,agree⟩ := pl_sourceSquare
      refine ⟨n,fun _ => false,C,fun i => T.toLinearMap.toAffineMap.comp (A i),pc,cover,?_⟩
      intro i p hp
      have eq := agree i p hp
      exact ⟨by change T (A i _) ∈ solidCube; rw [←eq]; exact small (.inr (mem_range_self p)),
        congrArg φ eq⟩
    · intro e p
      exact em.injective.mem_set_image.trans (attach e p)
  have bookSum : FixedPL.bandSum L b = φ '' squareBandSum K := by
    rw [←same_surgery K]
    have attachSet : ((K false ∪ K true) \ sourceSquare '' attachEdges) =
        ((K false ∪ K true) \ range sourceSquare) := by
      ext x
      by_cases use : x ∈ range sourceSquare
      · obtain ⟨p,rfl⟩ := use
        simp only [mem_diff,mem_union,attach,embedded_sourceSquare.injective.mem_set_image,mem_range_self,
          attachEdges,mem_setOf_eq]
        simp [face,or_comm]; tauto
      · have miss := fun (h : x ∈ sourceSquare '' attachEdges) => use (image_subset_range _ _ h)
        exact ⟨fun h => ⟨h.1,use⟩,fun h => ⟨h.1,miss⟩⟩
    change ((φ '' K false ∪ φ '' K true) \ (φ ∘ sourceSquare) '' attachEdges) ∪
      (φ ∘ sourceSquare) '' otherEdges = _
    calc
      _ = φ '' (((K false ∪ K true) \ sourceSquare '' attachEdges) ∪ sourceSquare '' otherEdges) := by
        simp only [image_union,image_diff em.injective,Set.image_comp]
      _ = φ '' surgeryOn sourceSquare K := by rw [attachSet]; rfl
  have unk : Unknot (FixedPL.bandSum L b) := by
    refine ⟨φ '' range f,liftSet _ (fun _ h => .inl (.inr (.inr h))) (.inr tri),
      φ ∘ f,em.comp ef,range_comp _ _,?_⟩
    rw [image_comp,edge,bookSum]
  have splitS : ∃ D, Splits D L := by
    let Q := (compactificationToSphere pole).trans (compactify T.toHomeomorph)
    have eq (D : Set Space) : Q '' (inSpace '' D) = φ '' D := by
      rw [image_image]
      exact image_congr (fun x _ => compactify_on _ x)
    have sides := sides_image Q sep
    rw [eq,eq,eq] at sides
    let mapRange : P ≃ₜ φ '' P := (em.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ P))).toHomeomorph.trans (Homeomorph.setCongr (by rw [range_comp,Subtype.range_coe]))
    exact ⟨φ '' P,liftSet _ (fun _ h => .inl (.inr (.inl h))) (.inl poly),
      ⟨r,pr,⟨shape.trans mapRange⟩⟩,sides⟩
  let actual := φ ∘ rectangle
  have inject : Function.Injective actual := em.injective.comp (fun p q eq =>
    Prod.swap_injective (embedded_sourceSquare.injective (show sourceSquare p.swap=sourceSquare q.swap from eq)))
  obtain ⟨_,D,⟨pl,sphereShape,sides⟩,u,lo,hi,cross⟩ := sch L actual bd splitS unk
  obtain ⟨R,onto⟩ := alex D sphereShape pl
  have which : Separates D (L i) (L (!i)) := by
    cases i
    · exact sides
    · exact sides_swap sides
  have live (e) : (L e).Nonempty := by
    change (φ '' K e).Nonempty
    rw [eqK]
    exact (range_nonempty _).image _
  obtain ⟨W,first,second,inv⟩ := chart_of_equatorial_separator which (live _) (live _) R onto
  let Q := compactify T.toHomeomorph
  have acts (x : Space) : Q (point x) = φ x := compactify_on _ _
  refine ⟨Q.trans W,2,by norm_num,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change W (Q (point x)) ∈ _
    rw [acts]
    exact first (mem_image_of_mem φ ((eqK i).symm ▸ hx))
  · rintro _ ⟨x,hx,rfl⟩
    change W (Q (point x)) ∈ _
    rw [acts]
    exact second (mem_image_of_mem φ ((eqK (!i)).symm ▸ hx))
  · have eq (p : Sq) : actual p ∈ D ↔ p.1=u := by
      have h (p : Sq) : actual p ∈ range actual ∩ D ↔ actual p ∈ D := by simp
      rw [←h,cross,inject.mem_set_image,mem_setOf_eq]
    have proper : SingleProperArc (point ∘ rectangle) ((Q.trans W) ⁻¹' (point '' sphere (0:Space) 2)) := by
      let c (s : Time) : Sq := (u,s)
      have ec : IsEmbedding c := ((continuous_const.prodMk continuous_id).isClosedEmbedding
        (fun _ _ h => congrArg Prod.snd h)).isEmbedding
      refine ⟨c,ec,?_,?_⟩
      · ext p
        change (∃ t, (u,t)=p) ↔ W (Q (point (rectangle p))) ∈ point '' sphere (0:Space) 2
        rw [acts]
        change (∃ t, (u,t)=p) ↔ actual p ∈ W ⁻¹' (point '' sphere (0:Space) 2)
        rw [inv,eq]
        exact ⟨fun ⟨t,h⟩ => (congrArg Prod.fst h).symm,fun h => ⟨p.2,Prod.ext h.symm rfl⟩⟩
      · intro t
        change (0<u ∧ u<1 ∧ 0<t ∧ t<1) ↔ t≠0 ∧ t≠1
        refine ⟨fun h => ⟨h.2.2.1.ne',h.2.2.2.ne⟩,fun h => ⟨lo,hi,?_,?_⟩⟩
        · exact lt_of_le_of_ne (show (0:Time) ≤ t from bot_le) h.1.symm
        · exact lt_of_le_of_ne (show t ≤ (1:Time) from le_top) h.2
    have rectEmb : IsEmbedding rectangle :=
      embedded_sourceSquare.comp (Homeomorph.prodComm Time Time).isEmbedding
    exact intersection_of_crossing ((finitePoint_openEmbedding pole).isEmbedding.comp rectEmb) proper

theorem b07_of_sources (cube : CernavskiiCubeCorollary) (repair : IsolatedArcRepair)
    (moise : MoiseInBing) (harrold : HarroldDisk)
    (sch : ScharlemannInMiyazaki) (alex : AlexanderInBrown) : B07SpanSupply := by
  intro J S a i s near
  obtain ⟨G,Xsquare,components,sumSegs⟩ := polygonal_model (interval_of_cube_and_repair cube repair) J s near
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
    calc squareBandSum K = PlanarBand.bandSum (G ∘ B) A := by
           rw [bandSum_edges,affine]; rfl
         _ = G '' PlanarBand.bandSum B a := by
           simp only [bandSum_edges,A,range_comp,image_union,image_diff G.injective,image_comp]
         _ = G '' S := congrArg (Set.image G) s.inverse_surgery
  obtain ⟨W,r,rp,inside,outside⟩ := s.split
  have topoSplit : SphereSeparated (K i) (K (!i)) := by
    refine ⟨G.symm.trans W,r,rp,?_,?_⟩ <;> rintro _ ⟨t,rfl⟩
    · simpa [A] using! inside (mem_range_self t)
    · simpa [A] using! outside (mem_range_self t)
  have compact (e) : IsCompact (K e) := isCompact_range (em e).continuous
  have plSplit := split_to_polyhedral (constant_case_of_moise (whole_space_of_moise moise)) (compact i) (compact (!i)) topoSplit
  have firstSplit : PolyhedralSplit (K false) (K true) := by
    cases i
    · exact plSplit
    · exact split_swap plSplit
  obtain ⟨U,_,_,_,unk⟩ := s.unknot
  change (U 1) '' S = roundCircle at unk
  have round : (G.symm.trans (U 1)) '' squareBandSum K = roundCircle := by
    rw [surgery,image_image]; simpa using! unk
  have disk := disk_to_polyhedral harrold (surgery.symm ▸ sumSegs) _ round

  have onBand := make_arc sch alex A i K (fun _ => rfl) loops apart (fun e p => attach e p.swap) firstSplit disk
  rw [←affine] at onBand
  obtain ⟨H,q,positive,ins,out,hit⟩ := pull_one_arc_sphere G a B i onBand
  rw [←range_comp] at ins out
  obtain ⟨Y,labels,span,_⟩ := span_from_unpointed_sphere pole J s H positive ins out hit
  exact ⟨Y,q,labels,span⟩

end
end TrexagonTransfer.SourceText.FixedPL
