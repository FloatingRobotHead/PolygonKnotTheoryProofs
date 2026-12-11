import TrexagonCompat
import Trefoil.SpectatorBoundaryMarks

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric OneHole
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {E : CrossingWindow K}

noncomputable def retainedSphereMarks (C : MarkedCrossingChart E) (r : ℝ → ℝ) : Set Space :=
  (K.curve '' E.D.retainedParams E.L) ∩
    ⋃ j ∈ ((E.D.sites.erase C.i : Finset ℝ) : Set ℝ), sphere (K.curve j) (r j)

theorem retainedSphereMarks_closed (C : MarkedCrossingChart E) (r : ℝ → ℝ) :
    IsClosed (C.retainedSphereMarks r) := by
  apply IsClosed.inter ((E.D.compact_params E.L).image (K.analytic.contDiff (n:=1)).continuous).isClosed
  exact (E.D.sites.erase C.i).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_sphere)

theorem two_sphere_cuts (f : ℝ → Space) (cf : Continuous f) (o : Space) {r l c h : ℝ}
    (lc : l<c) (ch : c<h) (enter : r<dist (f l) o)
    (inner : dist (f c) o<r) (exit : r<dist (f h) o) :
    ∃ p∈Ioo l c, ∃ q∈Ioo c h, f p∈sphere o r ∧ f q∈sphere o r := by
  let v (x : ℝ) := dist (f x) o
  have cv : Continuous v := cf.dist continuous_const
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc' lc.le cv.continuousOn (show r∈Icc (v c) (v l) from ⟨inner.le,enter.le⟩)
  obtain ⟨q,hq,eq'⟩ := intermediate_value_Icc ch.le cv.continuousOn (show r∈Icc (v c) (v h) from ⟨inner.le,exit.le⟩)
  have memp : p∈Ioo l c :=
    ⟨lt_of_le_of_ne hp.1 (by rintro rfl; exact enter.ne eq.symm),lt_of_le_of_ne hp.2 (by rintro rfl; exact inner.ne eq)⟩
  have memq : q∈Ioo c h :=
    ⟨lt_of_le_of_ne hq.1 (by rintro rfl; exact inner.ne eq'),lt_of_le_of_ne hq.2 (by rintro rfl; exact exit.ne eq'.symm)⟩
  exact ⟨p,memp,q,memq,eq,eq'⟩

end
end Trefoil.Tangle.MarkedCrossingChart

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology

theorem accessible_smoothing_with_sphere_marks {K : AnalyticKnot}
    (knotted : ¬IsUnknot (range K.curve)) (E : CrossingWindow K) (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, ∀ r : ℝ → ℝ,
      (∀ j∈E.D.sites.erase C.i, ∀ u∈({E.a,(E.D.cut C.i).1,(E.D.cut C.i).2} : Set ℝ),
        K.curve u∉sphere (K.curve j) (r j)) →
      C.AccessibleSlice E.b ∅ → ∀ᶠ s in 𝓝 E.b, C.AccessibleSlice s ∅ →
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)), ∃ G : GoodCut K,
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          (∀ x∈C.retainedSphereMarks r, H 1 x=x) ∧
          H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
          H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
          ∀ e (u : Time),
            H 1 (privateSidePoint K p e (u.val/4))=edge (C.physicalPath s e).endPoint (C.physicalPath s e).returnFoot u.val ∧
            H 1 (privateSidePoint K p e ((2-u.val)/4))=C.endCap s (face e) u ∧
            H 1 (privateSidePoint K p e ((1+u.val)/2))=edge (C.physicalPath s e).cutFoot (C.physicalPath s e).cutPoint u.val := by
  obtain ⟨C,use⟩ := private_cut_realization_of_accessible_slices knotted E F
  refine ⟨C,?_⟩
  intro r away center
  have Lb := E.times.2.1.trans E.times.2.2.1
  let M := C.retainedSphereMarks r
  have keep {s : ℝ} (h : E.L≤s) : M ⊆ K.curve '' E.D.retainedParams s := by
    rintro x ⟨⟨u,kept,rfl⟩,_⟩
    exact ⟨u,⟨⟨kept.1.1,kept.1.2.trans h⟩,kept.2⟩,rfl⟩
  have miss := straight_misses_retained_marks center (M:=M) (by
    rintro x ⟨⟨u,kept,rfl⟩,member⟩
    obtain ⟨j,js,on⟩ := mem_iUnion₂.mp member
    refine ⟨u,⟨⟨kept.1.1,kept.1.2.trans Lb.le⟩,kept.2⟩,rfl,?_⟩
    intro key
    rcases key with eq|eq|eq|eq
    · exact away j js _ (Or.inl eq) on
    · exact away j js _ (Or.inr (Or.inl eq)) on
    · exact away j js _ (Or.inr (Or.inr eq)) on
    · exact (kept.1.2.trans_lt Lb).ne eq)
  have ready := use M (C.retainedSphereMarks_closed r) miss (center.protect_retained (keep Lb.le))
  filter_upwards [ready,eventually_gt_nhds Lb] with s result near
  exact fun W => result (W.protect_retained (keep near.le))

end Trefoil.OneHole.Extraction
