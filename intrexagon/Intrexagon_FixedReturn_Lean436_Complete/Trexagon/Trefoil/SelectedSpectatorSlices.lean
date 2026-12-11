import TrexagonCompat
import Trefoil.PreparedPrivateLinks
import Trefoil.CubeCrossingPath

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Tangle CylinderGluing OneHole OneHole.Extraction SpectatorEdit
open OneHole.Extraction.ProofBlocks
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

noncomputable def CompatiblePrivateLabels (m : P.RoomMargin) (ab : a<t) : Prop :=
  ∀ j : Fin P.index.m, ∃ (z : Marks) (G : GoodCut K) (W : Space ≃ₜ Space) (r : ℝ),
    PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧ 0<r ∧
    MapsTo W (closedArc K z.1.1 z.1.2) (ball 0 r) ∧
    MapsTo W (closedArc K z.2.1 z.2.2 ∪ cthickening (m.width j) (K.curve '' F.later (P.site j))) (closedBall 0 r)ᶜ ∧
    ∃ (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space),
      Topology.IsEmbedding f ∧ Topology.IsEmbedding g ∧
      P.surgery j (fun _ => P.color j)=range f ∪ range g ∧
      H '' closedArc K z.1.1 z.1.2=range f ∧ H '' closedArc K z.2.1 z.2.2=range g ∧
      ∀ k, P.site k∈F.later (P.site j) → MapsTo H.symm ((P.bandedDiagram ab).room k)
        (cthickening (m.width j) (K.curve '' F.later (P.site j)))

theorem changing_switch_on_bracket {k ε : ℝ} {E : CrossingWindow K}
    (loss : LocalizedLoss K a t k ε E) : ∃ j : Fin P.index.m, ¬P.switchStatus j := by
  have ab : a<t := loss.anchor ▸ E.times.1.trans loss.bracket.2.1
  have near := P.boxes.uniform_shortcut_comparison P.index ab P.short P.lower P.upper
  obtain ⟨δ,pos,near⟩ := Metric.mem_nhdsWithin_iff.mp near
  let h := min δ (min (t-E.L) (E.R-t))/2
  have hp : 0<h := half_pos (lt_min pos (lt_min (sub_pos.mpr loss.bracket.2.1) (sub_pos.mpr loss.bracket.2.2.1)))
  have small : h<min δ (min (t-E.L) (E.R-t)) := by dsimp [h] at hp ⊢; linarith
  obtain ⟨hd,hL,hR⟩ := (lt_min_iff.mp small).imp_right lt_min_iff.mp
  have atOffset (x : ℝ) (lt : |x|<δ) (ne : x≠0) :
      AmbientIsotopic (shortcut K a (t+x)) (P.resolve (fun _ => decide (0<x))) :=
    near ⟨by simpa [Real.dist_eq] using! lt,by simpa using! ne⟩
  have after : AmbientIsotopic (shortcut K a (t+h)) (P.resolve (fun _ => true)) := by
    simpa [hp] using! atOffset h (by simpa [abs_of_pos hp] using! hd) hp.ne'
  have before' : AmbientIsotopic (shortcut K a (t-h)) (P.resolve (fun _ => false)) := by
    simpa [sub_eq_add_neg,show ¬0 < -h by linarith] using! atOffset (-h)
      (by simpa [abs_neg,abs_of_pos hp] using! hd) (neg_ne_zero.mpr hp.ne')
  by_contra! same
  have status := same_status_of_path_flips P.color (fun b => IsUnknot (P.resolve b)) same
  exact (loss.after (t+h) ⟨by linarith,by linarith⟩).2 (after.trans (status.mpr
    (before'.symm.trans (loss.before (t-h) ⟨by linarith,by linarith⟩).2)))

noncomputable def MatchedRoundSlice (ab : a<t) (i : Fin P.index.m) (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i))
    (s h : ℝ) (J : Finset (Fin P.index.m)) : Prop :=
  let u := fun _ : Fin P.index.m => P.color i
  let v := fun j => if j∈J then !P.color i else P.color i
  ∃ (r : J → ℝ) (R : ∀ j : J, P.RoundSite ab j.val u v (K.curve (P.site j.val)) (r j)),
    ∃ apart : Pairwise (fun j k : J => Disjoint
      (closedBall (R j).model.center (R j).model.radius) (closedBall (R k).model.center (R k).model.radius)),
    (∀ j : J, 0<r j ∧ closedBall (K.curve (P.site j.val)) (r j) ⊆ E.D.room (P.site j.val) ∧
      Disjoint (closedBall (K.curve (P.site j.val)) (r j)) (range (C.box s ∘ chordBand (C.height s)))) ∧
    (∀ j : J, ∀ x∈closedBall (K.curve (P.site j.val)) (r j),
      x∈E.D.family s ↔ x∈(R j).chart '' M.passage (u ∘ P.index.returned.symm) h) ∧
    AtSlice C s (of_ball_models (fun j : J => (R j).model) apart)

theorem split_of_compatible_labels {ab : a<t} {m : P.RoomMargin}
    (labels : P.CompatiblePrivateLabels m ab) (j : Fin P.index.m) :
    ∃ W : Space ≃ₜ Space, ∃ r>0, SeparatedSmoothing W r (P.surgery j (before P.color (P.color j) j)) := by
  obtain ⟨z,_,W,r,_,rp,ins,out,H,f,g,ef,eg,link,early,late,near⟩ := labels j
  have base := separatedSmoothing_of_source_labels H W ef eg link early late ins (fun _ hx => out (.inl hx))
  have left : SeparatedSmoothing (H.symm.trans W) r (P.surgery j (before P.color (P.color j) j)) := by
    rw [←P.diagram_surgery ab] at base ⊢
    apply (P.bandedDiagram ab).transfer j _ _ base
    intro k _ changed
    have later := P.displaced_site_set j ▸ mem_image_of_mem P.site changed.symm
    exact .inr (fun _ hx => out (.inr (near k later hx)))
  exact ⟨H.symm.trans W,r,rp,left⟩

theorem missing_span_on_bracket {ab : a<t} {m : P.RoomMargin}
    (labels : P.CompatiblePrivateLabels m ab) {k ε : ℝ} {E : CrossingWindow K}
    (loss : LocalizedLoss K a t k ε E) :
    ∃ (j : Fin P.index.m) (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned j))
      (w : Fin P.index.m → Bool) (W : Space ≃ₜ Space) (r : ℝ),
      (w=before P.color (P.color j) j ∨ w=after P.color (P.color j) j) ∧
      IsUnknot (P.resolve w) ∧ 0<r ∧
      bandSmoothing (M.box ∘ chordBand (signedElbowHeight (w j))) (P.resolve w)=P.surgery j w ∧
      SeparatedSmoothing W r (P.surgery j w) ∧
      ¬Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (w j)) (P.surgery j w)) := by
  obtain ⟨j,changes⟩ := P.changing_switch_on_bracket loss
  obtain ⟨W,r,rp,left⟩ := P.split_of_compatible_labels labels j
  obtain ⟨M,_,_,eqL,eqR,can⟩ := P.canonical_switch_on_physical_bands ab j
  let u := before P.color (P.color j) j
  let v := after P.color (P.color j) j
  have common : P.surgery j u=P.surgery j v := (P.common_surgery_and_recovery ab j).2.2.1
  by_cases l : IsUnknot (P.resolve u) → Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (u j)) (P.surgery j u))
  · have failed : ¬(IsUnknot (P.resolve v) → Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (v j)) (P.surgery j u))) :=
      fun vspan => changes (can l vspan)
    push_neg at failed
    exact ⟨j,M,v,W,r,.inr rfl,failed.1,rp,eqR.trans common,common ▸ left,common ▸ (fun ⟨x⟩ => failed.2.false x)⟩
  · push_neg at l
    exact ⟨j,M,u,W,r,.inl rfl,l.1,rp,eqL,left,(fun ⟨x⟩ => l.2.false x)⟩

theorem matched_empty_slice {ab : a<t} {i : Fin P.index.m} {ε : ℝ} {E : Event K}
    (loss : LocalizedLoss K a t (P.site i) ε E) (C : MarkedCrossingChart E.toCrossingWindow)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i)) :
    ∀ᶠ s in 𝓝 E.b, ∀ h : ℝ, |h|<1/4 → P.MatchedRoundSlice ab i E C M s h ∅ := by
  filter_upwards [P.localized_round_spectator_edits (ab:=ab) loss C M] with s build
  intro h hp
  obtain ⟨r,R,apart,loc,assemble⟩ := build ∅ (Finset.notMem_empty i) (fun _ => P.color i)
    (fun j => if j∈(∅ : Finset (Fin P.index.m)) then !P.color i else P.color i) h hp
  refine ⟨r,R,apart,loc,?_,assemble ?_⟩ <;> intro j <;> exact False.elim (Finset.notMem_empty j.val j.property)

theorem matched_event_slices_of_labels_and_spanning {ab : a<t} {m : P.RoomMargin}
    (labels : P.CompatiblePrivateLabels m ab) (B : SplitResolutionSpanningSpheres)
    {i : Fin P.index.m} {ε : ℝ} {E : Event K} (loss : LocalizedLoss K a t (P.site i) ε E)
    (C : MarkedCrossingChart E.toCrossingWindow)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i)) :
    ∀ᶠ s in 𝓝 E.b, ∀ (J : Finset (Fin P.index.m)), (∀ j∈J, P.site j∈F.later (P.site i)) →
      ∀ h : ℝ, |h|<1/4 → P.MatchedRoundSlice ab i E C M s h J := by
  filter_upwards [P.matched_empty_slice loss C M] with s empty
  intro J _ h small
  by_cases zero : J=∅
  · exact zero ▸ empty h small
  obtain ⟨j,N,w,W,r,_,unk,rp,surgery,split,absent⟩ := P.missing_span_on_bracket labels loss
  let b := w ∘ P.index.returned.symm
  have val : b (P.index.returned j)=w j := by simp [b]
  have tr := N.trace b
  rw [val] at tr
  have nz : signedElbowHeight (w j)≠0 := by cases w j <;> norm_num [signedElbowHeight]
  have sm : |signedElbowHeight (w j)|<1/4 := by cases w j <;> norm_num [signedElbowHeight,abs_div]
  exact (absent (surgery ▸ B _ _ _ (P.boxes.resolution_compact P.index b) unk nz sm tr
    ⟨W,r,rp,surgery.symm ▸ split⟩)).elim

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
