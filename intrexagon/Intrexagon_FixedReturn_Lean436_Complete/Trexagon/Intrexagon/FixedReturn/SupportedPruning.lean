import Intrexagon.FixedReturn.Support
import Intrexagon.FixedReturn.PreparationCones
import Intrexagon.FixedReturn.OrderedSubfamily
import Intrexagon.FixedReturn.FinitePrivateMotion
import Intrexagon.FixedReturn.GraphFamilyMotion
import IntrexagonGraphCutData436

/-!
# Removing the supported private cuts

Each supported cut is restored by its actual relative graph motion.  The
other arcs and chords lie in disjoint private rooms and are fixed by that
motion.  Finite composition therefore preserves the knot type of the full
edited trace while restoring exactly the omitted cuts.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

/-- The original arc of a private graph cut lies in its actual room. -/
theorem graph_cut_arc_inside_room
    {K : AnalyticKnot} {a f u : ℝ} {room : Set Space} {cut : ℝ×ℝ}
    (G : Intrexagon.GraphCutData K a f u room cut) :
    K.curve '' Icc cut.1 cut.2 ⊆ room := by
  rintro Y ⟨s,hs,rfl⟩
  apply G.support
  rw [mem_ball]
  exact (mem_closedBall.mp (G.near s hs)).trans_lt (by linarith [G.positive])

/-- The closed inserted chord lies in that same room, by convexity of the
smaller ball supplied by the original graph-cut construction. -/
theorem graph_cut_chord_inside_room
    {K : AnalyticKnot} {a f u : ℝ} {room : Set Space} {cut : ℝ×ℝ}
    (G : Intrexagon.GraphCutData K a f u room cut) (order : cut.1≤cut.2) :
    chordTrace K.curve cut.1 cut.2 ⊆ room := by
  rintro Y ⟨s,hs,rfl⟩
  have near : edge (K.curve cut.1) (K.curve cut.2) s∈
      closedBall (K.curve u) (G.radius/4) :=
    convex_closedBall (K.curve u) (G.radius/4)
      (G.near _ (left_mem_Icc.mpr order)) (G.near _ (right_mem_Icc.mpr order))
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  apply G.support
  rw [mem_ball]
  exact (mem_closedBall.mp near).trans_lt (by linarith [G.positive])

/-- A supported private chord is ambient isotopic to the original arc,
fixing the graph construction's exterior and a positive closed neighborhood
of the entire fixed return. -/
theorem supported_private_cut_motion
    {K : AnalyticKnot} {a c d f u l r : ℝ} {room : Set Space}
    (G : Intrexagon.GraphCutData K a f u room (c,d))
    (plane : AnchoredGoodCut K a f)
    (order : a<c ∧ c<d ∧ d<f ∧ f<a+1)
    (insideC : c∈Ioo l r) (insideD : d∈Ioo l r)
    (hit : plane.normal (K.curve c)=plane.level)
    (supported : SupportedWindow K a f l r) (regular : ¬contact K a f) :
    ∃δ>0, AmbientIsotopicFixing
      ({Y:Space | 2*G.radius≤dist Y (K.curve u) ∨
          G.height Y≤G.height (K.curve c) ∨ G.height (K.curve d)≤G.height Y} ∪
        cthickening δ (chordTrace K.curve a f))
      (chordTrace K.curve c d) (K.curve '' Icc c d) := by
  obtain ⟨H,nonzero,returnPlane,side⟩ := supported
  obtain ⟨δ,positive,J,forward,inverse,start,fixed,finish⟩ :=
    restore_supported_active_cut plane order insideC insideD hit G.height G.increasing
      H nonzero returnPlane (fun s hs => side s (Ioo_subset_Icc_self hs)) regular
      (K.curve u) G.radius G.positive G.near
  refine ⟨δ,positive,relative_isotopy_symm ?_⟩
  exact ⟨J,forward,inverse,start,fixed,finish⟩

namespace OrderedWindows

/-- Restore exactly the cuts outside `keep`.  The supporting planes are
only required for those restored cuts.  The resulting mixed trace is
ambient isotopic to the original fully edited trace. -/
theorem restore_supported_cuts
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (short : f<a+1) (regular : ¬contact K a f)
    (site : Fin n→ℝ) (rooms : Fin n→Set Space)
    (apart : Pairwise (fun i j => Disjoint (rooms i) (rooms j)))
    (graphs : ∀i,Intrexagon.GraphCutData K a f (site i) (rooms i) (W.left i,W.right i))
    (planes : ∀_i:Fin n,AnchoredGoodCut K a f)
    (hits : ∀i,(planes i).normal (K.curve (W.left i))=(planes i).level)
    (lower upper : Fin n→ℝ)
    (inside : ∀i,W.left i∈Ioo (lower i) (upper i) ∧ W.right i∈Ioo (lower i) (upper i))
    (keep : Finset (Fin n))
    (supported : ∀i,i∉keep → SupportedWindow K a f (lower i) (upper i)) :
    AmbientIsotopic (W.prefixTrace K.curve n) (W.mixedTrace K.curve keep) := by
  classical
  let base := K.curve '' W.retainedParams n ∪ chordTrace K.curve a f
  let B (i:Fin n) := chordTrace K.curve (W.left i) (W.right i)
  let A (i:Fin n) := if i∈keep then B i else K.curve '' Icc (W.left i) (W.right i)
  have motions (i:Fin n) (_hi:i∈(Finset.univ:Finset (Fin n))) :
      AmbientIsotopicFixing
        (base ∪ ⋃j∈(Finset.univ:Finset (Fin n)), ⋃(_ : j≠i), (A j ∪ B j)) (B i) (A i) := by
    by_cases kept : i∈keep
    · have same : A i=B i := if_pos kept
      rw [same]
      exact AmbientIsotopicFixing.refl _ _
    · obtain ⟨δ,positive,motion⟩ := supported_private_cut_motion (graphs i) (planes i)
        ⟨(W.order i).1,(W.order i).2.1,(W.order i).2.2,short⟩
        (inside i).1 (inside i).2 (hits i) (supported i kept) regular
      have safe :
          (base ∪ ⋃j∈(Finset.univ:Finset (Fin n)), ⋃(_ : j≠i), (A j ∪ B j)) ⊆
          {Y:Space | 2*(graphs i).radius≤dist Y (K.curve (site i)) ∨
            (graphs i).height Y≤(graphs i).height (K.curve (W.left i)) ∨
            (graphs i).height (K.curve (W.right i))≤(graphs i).height Y} ∪
            cthickening δ (chordTrace K.curve a f) := by
        intro Y hY
        rcases hY with inBase|other
        · rcases inBase with ⟨s,hs,rfl⟩|onReturn
          · exact Or.inl ((graphs i).retained s hs.1 (hs.2 i i.isLt))
          · exact Or.inr (self_subset_cthickening _ onReturn)
        · obtain ⟨j,_,other⟩ := mem_iUnion₂.mp other
          obtain ⟨different,other⟩ := mem_iUnion.mp other
          have inRoom : Y∈rooms j := by
            rcases other with inA|inB
            · by_cases jKept : j∈keep
              · have onChord : Y∈B j := by simpa only [A,if_pos jKept] using inA
                exact graph_cut_chord_inside_room (graphs j) (W.order j).2.1.le onChord
              · have onArc : Y∈K.curve '' Icc (W.left j) (W.right j) := by
                  simpa only [A,if_neg jKept] using inA
                exact graph_cut_arc_inside_room (graphs j) onArc
            · exact graph_cut_chord_inside_room (graphs j) (W.order j).2.1.le inB
          apply Or.inl
          apply Or.inl
          apply le_of_not_gt
          intro near
          exact disjoint_left.mp (apart different) inRoom ((graphs i).support near)
      have actual : A i=K.curve '' Icc (W.left i) (W.right i) := if_neg kept
      rw [actual]
      obtain ⟨J,forward,inverse,start,fixed,finish⟩ := motion
      exact ⟨J,forward,inverse,start,fun t Y hY => fixed t Y (safe hY),finish⟩
  have motion := finite_private_isotopy (Finset.univ:Finset (Fin n)) A B base motions
  have startTrace : base ∪ ⋃i∈(Finset.univ:Finset (Fin n)), B i=W.prefixTrace K.curve n := by
    simp only [base,B,prefixTrace,W.previousChords_full,Finset.mem_univ,iUnion_true]
    exact union_right_comm _ _ _
  have endTrace : base ∪ ⋃i∈(Finset.univ:Finset (Fin n)), A i=W.mixedTrace K.curve keep := by
    simp only [base,A,B,mixedTrace,Finset.mem_univ,iUnion_true]
  rw [startTrace,endTrace] at motion
  exact motion.forget

end OrderedWindows
end
end Trefoil.FixedReturn
