import TrexagonCompat
import PhysicalSpectatorTransfer
import LoopPersistence
import FocusCasesEditedClosures
import FocusPhysicalSplitTransfer

namespace Trefoil.OneHole.Extraction
open Set Metric Filter Topology PhysicalWall Tangle
open scoped Topology
noncomputable section
open private compact_closed_arc from LoopPersistence

theorem paired_marks_with_tolerance {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b δ : ℝ} (dp : 0<δ) (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (sc : simpleClosure K a l) (tc : simpleClosure K r b)
    (apart : Disjoint (closedArc K a l) (closedArc K r b)) :
    ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K z.1.1 z.1.2 → simpleClosure K z.2.1 z.2.2 →
      ∃ H : Space ≃ₜ Space, (∀ x,dist (H x) x<δ) ∧
        H '' closedArc K a l=closedArc K z.1.1 z.1.2 ∧
        H '' closedArc K r b=closedArc K z.2.1 z.2.2 := by
  obtain ⟨U,V,ou,ov,su,sv,pq⟩ := normal_separation (compact_closed_arc K a l).isClosed
    (compact_closed_arc K r b).isClosed apart
  have side (u v : ℝ) : edge (K.curve u) (K.curve v) '' Icc 0 1⊆closedArc K u v := by
    rintro _ ⟨k,hk,rfl⟩
    exact Or.inr ⟨1-k,⟨sub_nonneg.mpr hk.2,by linarith [hk.1]⟩,EndpointBall.revEdge _ _ _⟩
  have left := closed_arc_persistence_with_tolerance K np (half_pos dp) al (by linarith) sc
    ou.isClosed_compl (disjoint_left.mpr (fun _ h out => out (su (side _ _ h))))
  have right := closed_arc_persistence_with_tolerance K np (half_pos dp) rb (by linarith) tc
    ov.isClosed_compl (disjoint_left.mpr (fun _ h out => out (sv (side _ _ h))))
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) left,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) right] with z nearL nearR
  intro ls rs
  obtain ⟨F,fs,fixF,imF,_⟩ := nearL ls
  obtain ⟨G,gs,fixG,imG,_⟩ := nearR rs
  have stays {y} (hy : y∈U) : F y∈U := by
    by_contra out
    exact out ((F.injective (fixF (F y) out)).symm ▸ hy)
  refine ⟨F.trans G,fun x => (dist_triangle (G (F x)) (F x) x).trans_lt (by linarith [fs x,gs (F x)]),?_,?_⟩
  · change (fun x => G (F x)) '' _=_
    exact (image_congr (fun x hx => fixG _ (disjoint_left.mp pq (stays (su hx))))).trans imF
  · change (fun x => G (F x)) '' _=_
    exact (image_congr (fun x hx => congrArg G (fixF _ (disjoint_left.mp pq.symm (sv hx))))).trans imG

theorem fixed_buffered_private_sphere {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬LiesInPlane K) (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (sc : simpleClosure K a l) (tc : simpleClosure K r b)
    (apart : Disjoint (closedArc K a l) (closedArc K r b))
    {U V : Set Space} {m δ : ℝ} (mn : 0≤m) (dp : 0<δ)
    (near : ∃ᶠ z : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K z.1.1 z.1.2 ∧
      simpleClosure K z.2.1 z.2.2 ∧ SphereSeparated
        (closedArc K z.2.1 z.2.2 ∪ cthickening (m+δ) V)
        (closedArc K z.1.1 z.1.2 ∪ cthickening (m+δ) U)) :
    SphereSeparated (closedArc K r b ∪ cthickening m V) (closedArc K a l ∪ cthickening m U) := by
  obtain ⟨z,⟨ls,rs,J,ρ,pos,v,u⟩,move⟩ := (near.and_eventually
    (paired_marks_with_tolerance np dp al lr rb span sc tc apart)).exists
  obtain ⟨H,small,early,late⟩ := move ls rs
  have tube {M : Set Space} {x} (hx : x∈cthickening m M) : H x∈cthickening (m+δ) M := by
    rw [add_comm]
    exact cthickening_cthickening_subset dp.le mn M
      (mem_cthickening_of_dist_le _ x δ _ hx (small x).le)
  exact ⟨H.trans J,ρ,pos,fun x hx => v (hx.elim (fun h => Or.inl (late ▸ mem_image_of_mem H h))
    (fun h => Or.inr (tube h))),fun x hx => u (hx.elim
      (fun h => Or.inl (early ▸ mem_image_of_mem H h)) (fun h => Or.inr (tube h)))⟩

end
end Trefoil.OneHole.Extraction
