import TrexagonCompat
import Trefoil.ClosureMotionWithBuffer
import Trefoil.BufferedPrivateMarks

namespace Trefoil.OneHole.Extraction
open Set Metric Filter PhysicalWall
open scoped Topology
open private compact_closed_arc from LoopPersistence
noncomputable section

theorem paired_closure_motion_with_buffers {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b δ : ℝ} (dp : 0<δ) (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V)
    (early : Disjoint (edge (K.curve l) (K.curve a) '' Ioo 0 1) ((K.curve '' Icc a l) \ U))
    (late : Disjoint (edge (K.curve b) (K.curve r) '' Ioo 0 1) ((K.curve '' Icc r b) \ V))
    (apart : Disjoint (closedArc K a l) (closedArc K r b)) :
    ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K z.1.1 z.1.2 → simpleClosure K z.2.1 z.2.2 →
      ∃ H : Space ≃ₜ Space, (∀ x, dist (H x) x<δ) ∧
        MapsTo H (closedArc K a l) (closedArc K z.1.1 z.1.2 ∪ cthickening δ U) ∧
        MapsTo H (closedArc K r b) (closedArc K z.2.1 z.2.2 ∪ cthickening δ V) := by
  obtain ⟨P,Q,op,oq,intoP,intoQ,pq⟩ := normal_separation (compact_closed_arc K a l).isClosed
    (compact_closed_arc K r b).isClosed apart
  have side (u v : ℝ) : edge (K.curve u) (K.curve v) '' Icc 0 1⊆closedArc K u v := by
    rintro _ ⟨k,hk,rfl⟩
    exact Or.inr ⟨1-k,⟨sub_nonneg.mpr hk.2,by linarith [hk.1]⟩,EndpointBall.revEdge _ _ _⟩
  have member (u v : ℝ) : K.curve u ∈ closedArc K u v :=
    side u v ⟨0,left_mem_Icc.mpr zero_le_one,by simp [edge]⟩
  have lm := closure_motion_with_buffer K np (half_pos dp) al (by linarith) ou early op.isClosed_compl
    ⟨_,disjoint_left.mp pq.symm (intoQ (member r b))⟩
    (disjoint_left.mpr (fun _ h out => out (intoP (side _ _ h))))
  have rm := closure_motion_with_buffer K np (half_pos dp) rb (by linarith) ov late oq.isClosed_compl
    ⟨_,disjoint_left.mp pq (intoP (member a l))⟩
    (disjoint_left.mpr (fun _ h out => out (intoQ (side _ _ h))))
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) lm,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) rm] with z left right
  intro ls rs
  obtain ⟨F,fs,fixF,imF⟩ := left ls
  obtain ⟨G,gs,fixG,imG⟩ := right rs
  have stays {y} (hy : y∈P) : F y∈P := by
    by_contra out
    exact out ((F.injective (fixF (F y) out)).symm ▸ hy)
  have grow (S : Set Space) : cthickening (δ/2) S ⊆ cthickening δ S :=
    cthickening_mono (half_le_self dp.le) _
  refine ⟨F.trans G,fun x => (dist_triangle (G (F x)) (F x) x).trans_lt
    (by linarith [fs x,gs (F x)]),?_,?_⟩
  · intro y h
    change G (F y)∈_
    rw [fixG _ (disjoint_left.mp pq (stays (intoP h)))]
    exact (imF h).imp_right (fun h => grow U h)
  · intro y h
    change G (F y)∈_
    rw [fixF _ (disjoint_left.mp pq.symm (intoQ h))]
    exact (imG h).imp_right (fun h => grow V h)

theorem sphere_of_buffered_good_cuts {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b q : ℝ} (pos : 0<q) (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V)
    (early : Disjoint (edge (K.curve l) (K.curve a) '' Ioo 0 1) ((K.curve '' Icc a l) \ U))
    (late : Disjoint (edge (K.curve b) (K.curve r) '' Ioo 0 1) ((K.curve '' Icc r b) \ V))
    (apart : Disjoint (closedArc K a l) (closedArc K r b))
    (cuts : ∃ᶠ z : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K z.1.1 z.1.2 ∧
      simpleClosure K z.2.1 z.2.2 ∧ SphereSeparated
        (closedArc K z.2.1 z.2.2 ∪ cthickening (q+q) V)
        (closedArc K z.1.1 z.1.2 ∪ cthickening (q+q) U)) :
    SphereSeparated (closedArc K r b ∪ cthickening q V) (closedArc K a l ∪ cthickening q U) := by
  obtain ⟨z,⟨ls,rs,J,ρ,rp,inside,outside⟩,move⟩ := (cuts.and_eventually
    (paired_closure_motion_with_buffers np pos al lr rb span ou ov early late apart)).exists
  obtain ⟨H,small,e,l'⟩ := move ls rs
  have shifted {S : Set Space} {x : Space} (h : x∈cthickening q S) : H x∈cthickening (q+q) S :=
    cthickening_cthickening_subset pos.le pos.le S
      (mem_cthickening_of_dist_le _ x q _ h (small x).le)
  have grow (S : Set Space) : cthickening q S ⊆ cthickening (q+q) S :=
    cthickening_mono (le_add_of_nonneg_right pos.le) _
  refine ⟨H.trans J,ρ,rp,?_,?_⟩
  · intro y hy
    exact inside (hy.elim (fun h => (l' h).imp_right (fun h => grow V h)) (fun h => Or.inr (shifted h)))
  · intro y hy
    exact outside (hy.elim (fun h => (e h).imp_right (fun h => grow U h)) (fun h => Or.inr (shifted h)))

end
end Trefoil.OneHole.Extraction
