import TrexagonCompat
import Trefoil.CappedPersistence

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section
open private compact_closed_arc from LoopPersistence
open private motion_of_ball_support from Trefoil.CappedSmoothing

theorem nearby_original_loops_of_prepared_cap {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r f b t η : ℝ} (al : a<l) (lr : l<r) (short : b<a+1)
    (data : PreparedCap K a l r f b t η)
    (apart : Disjoint (closedArc K a l) (cappedClosure K r f b))
    (pole : Disjoint (closedArc K a l) (closedBall (K.curve t) η))
    (capBall : Disjoint (closedArc K a l) (closedBall (K.curve b) (dist (K.curve f) (K.curve b)))) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 → simpleClosure K p.2.1 p.2.2 →
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' closedArc K a l=closedArc K p.1.1 p.1.2 ∧
        H 1 '' cappedClosure K r f b=closedArc K p.2.1 p.2.2 ∧
        MapsClosureChord (H 1) K a l p.1.1 p.1.2 ∧ MapsClosureChord (H 1) K r b p.2.1 p.2.2 := by
  let A := closedArc K a l
  let B := cappedClosure K r f b
  let W := (B ∪ closedBall (K.curve t) η) ∪ closedBall (K.curve b) (dist (K.curve f) (K.curve b))
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have compactB : IsCompact B := ((isCompact_Icc.image cf).union (isCompact_Icc.image
    (by unfold edge; fun_prop))).union (isCompact_Icc.image (by unfold edge; fun_prop))
  have cw : IsCompact W := (compactB.union (isCompact_closedBall ..)).union (isCompact_closedBall ..)
  have ca := compact_closed_arc K a l
  have dis : Disjoint A W := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨apart,pole⟩,capBall⟩
  obtain ⟨U₀,V₀,ou,ov,su,sv,uv⟩ := normal_separation ca.isClosed cw.isClosed dis
  obtain ⟨R,rp,bound⟩ := (ca.union cw).isBounded.subset_ball_lt 0 (0 : Space)
  let U := U₀ ∩ ball 0 R
  let V := V₀ ∩ ball 0 R
  have aU : A⊆U := fun _ h => ⟨su h,bound (.inl h)⟩
  have wV : W⊆V := fun _ h => ⟨sv h,bound (.inr h)⟩
  have bV : B⊆V := fun _ h => wV (.inl (.inl h))
  have uv' : Disjoint U V := uv.mono inter_subset_left inter_subset_left
  have first := closed_arc_relative_persistence_marked K np al (by linarith [data.before,data.after])
    data.firstSimple (ou.inter isOpen_ball).isClosed_compl (Set.disjoint_left.mpr (fun _ hx out => out (aU hx)))
  have second := capped_closure_persistence K np data.before data.after (by linarith) data.frame data.side data.radial
    (ov.inter isOpen_ball).isClosed_compl (Set.disjoint_left.mpr (fun _ hx out => out (bV hx)))
    (fun x outside => le_of_not_ge (fun h => outside (wV (.inr h))))
  have near := second.and data.nearby
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) first,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) near] with p early late
  intro es ls
  obtain ⟨F,fixF,imF,markF⟩ := early es
  obtain ⟨G,fixG,imG,markG⟩ := late.1 ls
  obtain ⟨J,fixJ,imJ,markJ⟩ := late.2 ls
  let L := G.trans J.symm
  have fixL (x) (out : x∉V) : L x=x := by
    change J.symm (G x)=x
    rw [fixG x out]
    exact J.symm_apply_eq.mpr (fixJ x (fun ball => out (wV (.inl (.inr (ball_subset_closedBall ball)))))).symm
  have imL : L '' B=closedArc K p.2.1 p.2.2 := by
    change (J.symm ∘ G) '' B=_
    rw [image_comp,imG,←imJ,image_image]; simp
  have markL : MapsClosureChord L K r b p.2.1 p.2.2 := by
    intro u hu
    change J.symm (G _)=_
    rw [markG u hu]; exact J.symm_apply_eq.mpr (markJ u hu).symm
  have inU {x} (hx : x∈A) : F x∈U := by
    by_contra out
    exact out ((F.injective (fixF (F x) out)).symm ▸ aU hx)
  let P := F.trans L
  have onA (x) (hx : x∈A) : P x=F x := fixL _ (Set.disjoint_left.mp uv' (inU hx))
  have onB (x) (hx : x∈B) : P x=L x := congrArg L (fixF _ (Set.disjoint_left.mp uv'.symm (bV hx)))
  obtain ⟨H,ch,ih,z,last⟩ := motion_of_ball_support P 0 rp (fun x out => by
    change L (F x)=x
    rw [fixF x (fun inside => out inside.2),fixL x (fun inside => out inside.2)])
  refine ⟨H,ch,ih,z,?_⟩
  rw [last]
  refine ⟨(image_congr onA).trans imF,(image_congr onB).trans imL,?_,?_⟩
  · intro u hu
    apply (onA _ (.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩)).trans (markF u hu)
  · intro u hu
    apply (onB _ (.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩)).trans (markL u hu)

end
end Trefoil.OneHole.Extraction
