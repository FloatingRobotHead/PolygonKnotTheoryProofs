import TrexagonCompat
import MarkedChordFamily
import Trexagon

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private theorem label_of_common_point (S : Bool → Set Space)
    (disj : Disjoint (S false) (S true)) {f e : Bool} {x : Space}
    (hf : x ∈ S f) (he : x ∈ S e) : f = e := by
  cases f <;> cases e
  · rfl
  · exact False.elim (Set.disjoint_left.mp disj hf he)
  · exact False.elim (Set.disjoint_left.mp disj he hf)
  · rfl

private theorem closedArc_preconnected (K : AnalyticKnot) {a b : ℝ} (ab : a ≤ b) :
    IsPreconnected (closedArc K a b) := by
  have c := (K.analytic.contDiff (n := 1)).continuous
  have e : Continuous (edge (K.curve b) (K.curve a)) := by unfold edge; fun_prop
  apply IsPreconnected.union' _ (isPreconnected_Icc.image _ c.continuousOn)
    (isPreconnected_Icc.image _ e.continuousOn)
  exact ⟨K.curve b, ⟨b,right_mem_Icc.mpr ab,rfl⟩, ⟨0,by simp,by simp [edge]⟩⟩

private theorem label_images {A B : Set Space} {S : Bool → Set Space} (H : Space ≃ₜ Space)
    (ca : IsPreconnected A) (cb : IsPreconnected B) (closed : ∀ e, IsClosed (S e))
    (nonempty : ∀ e, (S e).Nonempty) (apart : Disjoint (S false) (S true))
    (all : H '' (A ∪ B) = S false ∪ S true) :
    ∃ e : Bool, H '' A = S e ∧ H '' B = S (!e) := by
  rw [image_union] at all
  have chooseSide (D : Set Space) (conn : IsPreconnected D)
      (sub : H '' D ⊆ S false ∪ S true) : H '' D ⊆ S false ∨ H '' D ⊆ S true := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (conn.image _ H.continuous.continuousOn)
      _ _ (closed false) (closed true) sub
    simp [apart.inter_eq]
  have eqs {X Y U V : Set Space} (dis : Disjoint U V) (cover : X ∪ Y = U ∪ V)
      (xu : X ⊆ U) (yv : Y ⊆ V) : X = U ∧ Y = V := by
    have back := cover.ge
    exact ⟨Subset.antisymm xu (fun _ hu => (back (Or.inl hu)).resolve_right
      (fun hy => Set.disjoint_left.mp dis hu (yv hy))),
      Subset.antisymm yv (fun _ hv => (back (Or.inr hv)).resolve_left
      (fun hx => Set.disjoint_left.mp dis (xu hx) hv))⟩
  rcases chooseSide A ca (all ▸ subset_union_left) with l | r <;>
    rcases chooseSide B cb (all ▸ subset_union_right) with l' | r'
  · obtain ⟨x,hx⟩ := nonempty true
    exact (Set.disjoint_left.mp apart ((union_subset l l') (all.ge (Or.inr hx))) hx).elim
  · exact ⟨false,eqs apart all l r'⟩
  · exact ⟨true,eqs apart.symm (all.trans (union_comm ..)) r l'⟩
  · obtain ⟨x,hx⟩ := nonempty false
    exact (Set.disjoint_left.mp apart hx ((union_subset r r') (all.ge (Or.inl hx)))).elim

theorem private_cut_labels_of_surgery_transport {K : AnalyticKnot} {E : CrossingWindow K}
    (C : Tangle.MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ {a l r b : ℝ} {G : GoodCut K}, PrivateCut K a l r b G →
      ∀ H : Space ≃ₜ Space,
      H '' (closedArc K a l ∪ closedArc K r b) =
        Tangle.bandSmoothing (C.box s ∘ Tangle.chordBand (C.height s)) (E.D.family s) →
      ∃ e : Bool, H '' closedArc K a l = range (C.smoothingCircle s e) ∧
        H '' closedArc K r b = range (C.smoothingCircle s (!e)) ∧
        (∀ f u, C.endCap s (Tangle.MarkedCrossingChart.face f) u ∈ H '' closedArc K a l ↔ f = e) ∧
        (¬ HasTrefoilHexagon K → SphereSeparated
          (range (C.smoothingCircle s e)) (range (C.smoothingCircle s (!e)))) := by
  filter_upwards [C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds,
    C.smoothingCircles_bandSurgery] with s tr surgery
  intro a l r b G cut H all
  let S := fun e => range (C.smoothingCircle s e)
  obtain ⟨e,first,second⟩ := label_images (S := S) H (closedArc_preconnected K cut.order.1.le)
    (closedArc_preconnected K cut.order.2.2.1.le)
    (fun f => (isCompact_range (tr.1 f).1.continuous).isClosed) (fun _ => range_nonempty _)
    tr.2 (all.trans surgery)
  refine ⟨e,first,second,?_,?_⟩
  · intro f u
    rw [first]
    have onFace : C.endCap s (Tangle.MarkedCrossingChart.face f) u ∈ S f := by
      dsimp [S]; rw [(tr.1 f).2]; exact Or.inr (mem_range_self u)
    constructor
    · intro onFirst
      exact label_of_common_point S tr.2 (f := f) (e := e)
        (x := C.endCap s (Tangle.MarkedCrossingChart.face f) u) onFace onFirst
    · rintro rfl; exact onFace
  · intro none
    obtain ⟨W,ρ,pos,left,right⟩ := private_loops_split_of_no_trexagon cut none
    change SphereSeparated (S e) (S (!e))
    rw [← first, ← second]
    refine ⟨H.symm.trans W,ρ,pos,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩; simpa using! left hx
    · rintro _ ⟨x,hx,rfl⟩; simpa using! right hx

end Trefoil.OneHole.Extraction
