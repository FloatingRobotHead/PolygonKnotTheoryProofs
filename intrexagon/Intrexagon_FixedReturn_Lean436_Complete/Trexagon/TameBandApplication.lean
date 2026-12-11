import TrexagonCompat
import FixedPLApplication
import FixedPLSphere
import SetwiseArcApplication
import SourceModelChecks

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart PlanarBand PlanarBand.Direct
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

open private sourceSquare embedded_sourceSquare pl_sourceSquare same_surgery from PublishedBand
open private shrink from FixedPLApplication
open private split_swap sides_swap sides_image from PLBandTheorem
open private pull_back_standard compactify compactify_on from TrexagonBandCore

noncomputable def JointlyTameBand (L : Bool → Set S) (b : Sq → S) : Prop :=
  ∃ H : S ≃ₜ S, MiyazakiBand (fun e => H '' L e) (H ∘ b)

noncomputable def AmbientUnknot (K : Set S) : Prop :=
  ∃ H : S ≃ₜ S, H '' K = point '' roundCircle

noncomputable def AmbientSplitSphere (D : Set S) (L : Bool → Set S) : Prop :=
  (∃ H : S ≃ₜ S, H '' D = equator) ∧ Separates D (L false) (L true)

noncomputable def BandUnknotTame : Prop :=
  ∀ (L : Bool → Set S) (b : Sq → S), JointlyTameBand L b →
    (∃ D, AmbientSplitSphere D L) →
    AmbientUnknot (((L false ∪ L true) ∪ b '' squareRim) \ b '' openAttaching) →
    (∀ e, AmbientUnknot (L e)) ∧
      ∃ D, AmbientSplitSphere D L ∧ ∃ u : Time, 0 < u ∧ u < 1 ∧
        range b ∩ D = b '' {p : Sq | p.1 = u}

private theorem round_sides (A B : Set S) (a : A ⊆ south) (b : B ⊆ north) :
    Separates equator A B := by
  have cont : Continuous Direct.height := by
    unfold Direct.height
    exact continuous_subtype_val.inner continuous_const
  refine ⟨south,north,isOpen_lt cont continuous_const,isOpen_lt continuous_const cont,?_,?_,a,b⟩
  · exact disjoint_left.mpr fun x h k => (show Direct.height x < 0 from h).asymm (show 0 < Direct.height x from k)
  · ext x
    change Direct.height x < 0 ∨ 0 < Direct.height x ↔ Direct.height x ≠ 0
    exact ⟨fun h => h.elim LT.lt.ne LT.lt.ne',lt_or_gt_of_ne⟩

private theorem lift_split (L : Bool → Set S) (i : Bool) (T : Space ≃ₜ Space)
    (K : Bool → Set Space) (image : ∀ e, L e = (point ∘ T) '' K e)
    (split : SphereSeparated (K i) (K (!i))) : ∃ D, AmbientSplitSphere D L := by
  obtain ⟨W,r,pos,inside,out⟩ := split
  let c : ℝ := 2/r
  have hc : 0 < c := div_pos (by norm_num) pos
  let scale := (LinearEquiv.smulOfNeZero ℝ Space c hc.ne').toContinuousLinearEquiv.toHomeomorph
  let F := (T.symm.trans W).trans scale
  let Q := compactify F
  have norm_scale (y : Space) : ‖scale y‖ = c * ‖y‖ := by
    change ‖c • y‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  have cr : c*r = 2 := div_mul_cancel₀ _ pos.ne'
  have top : Q '' L i ⊆ south := by
    rw [image,hemisphere_models.1]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Function.comp_apply,compactify_on]
    refine ⟨_,?_,rfl⟩
    change dist (scale (W (T.symm (T x)))) 0 < 2
    rw [T.symm_apply_apply,dist_zero_right,norm_scale,←cr]
    exact mul_lt_mul_of_pos_left (by simpa [mem_ball,dist_zero_right] using! inside hx) hc
  have bottom : Q '' L (!i) ⊆ north := by
    rw [image,hemisphere_models.2.1]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Function.comp_apply,compactify_on]
    intro bad
    have mem := (finitePoint_openEmbedding pole).injective.mem_set_image.mp bad
    change dist (scale (W (T.symm (T x)))) 0 ≤ 2 at mem
    rw [T.symm_apply_apply,dist_zero_right,norm_scale,←cr] at mem
    exact out hx (by simpa [mem_closedBall,dist_zero_right] using! (le_of_mul_le_mul_left mem hc))
  have both := sides_image Q.symm (round_sides _ _ top bottom)
  simp only [image_image, Homeomorph.symm_apply_apply, image_id', Homeomorph.coe_toEquiv] at both
  refine ⟨Q.symm '' equator,⟨Q,by rw [image_image]; simp⟩,?_⟩
  cases i
  · exact both
  · exact sides_swap both

private theorem tame_arc (sch : BandUnknotTame) (A : Bool → CircleMap) (i : Bool)
    (K : Bool → Set Space) (eqK : ∀ e, K e = range (A e))
    (loops : ∀ e, SimplePolygon (K e)) (apart : Disjoint (K false) (K true))
    (attach : ∀ e p, sourceSquare p ∈ K e ↔ p.2=face e)
    (split : SphereSeparated (K i) (K (!i)))
    (round : ∃ H : Space ≃ₜ Space, H '' squareBandSum K = roundCircle) :
    OneArcSphere A rectangle i := by
  have cK (e) : IsCompact (K e) := by
    obtain ⟨a,emb,hit⟩ := (loops e).2
    exact hit ▸ isCompact_range emb.continuous
  let all := (K false ∪ K true) ∪ range sourceSquare
  have ca : IsCompact all := ((cK false).union (cK true)).union (isCompact_range embedded_sourceSquare.continuous)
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
      · exact .inl (.inl hx)
      · exact .inl (.inr hx)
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

  let actual := φ ∘ rectangle
  have inject : Function.Injective actual := em.injective.comp (fun p q eq =>
    Prod.swap_injective (embedded_sourceSquare.injective (show sourceSquare p.swap=sourceSquare q.swap from eq)))
  have std : MiyazakiBand L actual := bd
  have joint : JointlyTameBand L actual := by
    refine ⟨Homeomorph.refl _,?_⟩
    simpa [Function.comp_def] using! std
  obtain ⟨H,standard⟩ := round
  have unk : AmbientUnknot (((L false ∪ L true) ∪ actual '' squareRim) \ actual '' openAttaching) := by
    rw [←book_exchange L actual std]
    change AmbientUnknot (FixedPL.bandSum L b)
    rw [bookSum]
    refine ⟨compactify (T.toHomeomorph.symm.trans H),?_⟩
    rw [image_image,←standard,image_image]
    apply image_congr
    intro x _
    change compactify _ (point (T x)) = point (H x)
    rw [compactify_on]
    simp
  obtain ⟨_,D,⟨⟨R,onto⟩,sides⟩,u,lo,hi,cross⟩ :=
    sch L actual joint (lift_split L i T.toHomeomorph K (fun _ => rfl) split) unk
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

theorem b07_of_setwise_source (source : SetwiseIntervalStraightening)
    (sch : BandUnknotTame) : B07SpanSupply := by
  intro J S a i s near
  obtain ⟨G,Xsquare,components,_⟩ := polygonal_model_of_setwise (supported_of_setwise_interval source) J s near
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
  obtain ⟨U,_,_,_,unk⟩ := s.unknot
  change (U 1) '' S = roundCircle at unk
  have round : (G.symm.trans (U 1)) '' squareBandSum K = roundCircle := by
    rw [surgery,image_image]; simpa using! unk
  have onBand := tame_arc sch A i K (fun _ => rfl) loops apart (fun e p => attach e p.swap) topoSplit ⟨_,round⟩
  rw [←affine] at onBand
  obtain ⟨H,q,positive,ins,out,hit⟩ := pull_one_arc_sphere G a B i onBand
  rw [←range_comp] at ins out
  obtain ⟨Y,labels,span,_⟩ := span_from_unpointed_sphere pole J s H positive ins out hit
  exact ⟨Y,q,labels,span⟩

theorem b07_of_tame_band (cube : CernavskiiCubeCorollary) (repair : SetwiseArcRepair)
    (sch : BandUnknotTame) : B07SpanSupply :=
  b07_of_setwise_source (setwise_interval_of_cube cube repair) sch

end
end TrexagonTransfer.SourceText.FixedPL
