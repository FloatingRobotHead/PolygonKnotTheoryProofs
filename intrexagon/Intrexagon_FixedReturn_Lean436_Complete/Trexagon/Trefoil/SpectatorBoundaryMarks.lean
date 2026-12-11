import TrexagonCompat
import Trefoil.AccessiblePhysicalSmoothing

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section
open private straight_in_triangle from Trefoil.AccessiblePhysicalSmoothing

variable {K : AnalyticKnot} {E : CrossingWindow K}

noncomputable def spectatorSourceEnds (C : MarkedCrossingChart E) : Set Space :=
  ⋃ j ∈ ((E.D.sites.erase C.i : Finset ℝ) : Set ℝ),
    {K.curve (E.D.cut j).1,K.curve (E.D.cut j).2}

private theorem sourceEnds_finite (C : MarkedCrossingChart E) : C.spectatorSourceEnds.Finite :=
  (E.D.sites.erase C.i).finite_toSet.biUnion (fun _ _ => (finite_singleton _).insert _)

private theorem kept_source_end (C : MarkedCrossingChart E) {s : ℝ} (hs : E.L≤s) :
    ∀ x∈C.spectatorSourceEnds, ∃ u ∈ E.D.retainedParams s, x=K.curve u ∧
      u∉({E.a,(E.D.cut C.i).1,(E.D.cut C.i).2,s} : Set ℝ) := by
  intro x hx
  obtain ⟨j,hj,mark⟩ := mem_iUnion₂.mp hx
  obtain ⟨ji,jSite⟩ := Finset.mem_erase.mp hj
  obtain ⟨aj,jl,jr,rL⟩ := E.D.order j jSite
  have sub (u) (hu : u∈Icc (E.D.cut j).1 (E.D.cut j).2) (endpt : u=(E.D.cut j).1 ∨ u=(E.D.cut j).2) :
      u∈E.D.retainedParams s ∧ u∉({E.a,(E.D.cut C.i).1,(E.D.cut C.i).2,s} : Set ℝ) := by
    have ua := aj.trans_le hu.1
    have us := (hu.2.trans_lt rL).trans_le hs
    have other (k) (ks : k∈E.D.sites) (ne : j≠k) : u∉Icc (E.D.cut k).1 (E.D.cut k).2 :=
      fun hin => Set.disjoint_left.mp (E.D.apart jSite ks ne)
        (E.D.localArc j jSite ⟨u,hu,rfl⟩) (E.D.localArc k ks ⟨u,hin,rfl⟩)
    have gap := other C.i C.site ji
    have lr := (E.D.order C.i C.site).2.1.trans (E.D.order C.i C.site).2.2.1
    refine ⟨⟨⟨ua.le,us.le⟩,?_⟩,?_⟩
    · intro k ks inner
      by_cases eq : j=k
      · subst k; rcases endpt with e|e
        · exact inner.1.ne e.symm
        · exact inner.2.ne e
      · exact other k ks eq (Ioo_subset_Icc_self inner)
    · simp only [mem_insert_iff,mem_singleton_iff,not_or]
      exact ⟨ua.ne',fun eq => gap (by rw [eq]; exact left_mem_Icc.mpr lr.le),
        fun eq => gap (by rw [eq]; exact right_mem_Icc.mpr lr.le),us.ne⟩
  rcases mark with eq|eq
  · obtain ⟨kept,ne⟩ := sub _ (left_mem_Icc.mpr (jl.trans jr).le) (.inl rfl)
    exact ⟨_,kept,eq,ne⟩
  · obtain ⟨kept,ne⟩ := sub _ (right_mem_Icc.mpr (jl.trans jr).le) (.inr rfl)
    exact ⟨_,kept,eq,ne⟩

noncomputable def AccessibleSlice.protect_retained {C : MarkedCrossingChart E} {s : ℝ} {M : Set Space}
    (W : C.AccessibleSlice s ∅) (kept : M ⊆ K.curve '' E.D.retainedParams s) :
    C.AccessibleSlice s M := by
  have parts : K.curve '' E.D.retainedParams s ⊆ C.sourcePieces s := by
    rintro _ ⟨u,m,rfl⟩
    rcases le_or_gt u (E.D.cut C.i).1 with h|h
    · exact Or.inl ⟨u,⟨m.1.1,h⟩,rfl⟩
    · exact Or.inr ⟨u,⟨le_of_not_gt (fun lt => m.2 C.i C.site ⟨h,lt⟩),m.1.2⟩,rfl⟩
  have eq : C.sourcePieces s ∪ M=C.sourcePieces s ∪ ∅ := by
    rw [union_empty,union_eq_left.mpr (kept.trans parts)]
  refine ⟨by rw [eq]; exact W.early,by rw [eq]; exact W.late,{ W.spectators with clearance := ?_ }⟩
  intro j mem x hx
  apply W.spectators.clearance j mem
  rcases hx with (mark|trace)|old
  · exact Or.inr (kept mark)
  · exact Or.inl (Or.inr trace)
  · exact Or.inr old

noncomputable def AccessibleSlice.protect_source_ends {C : MarkedCrossingChart E} {s : ℝ}
    (W : C.AccessibleSlice s ∅) (hs : E.L≤s) : C.AccessibleSlice s C.spectatorSourceEnds :=
  W.protect_retained (fun x hx => by
    obtain ⟨u,m,eq,_⟩ := C.kept_source_end hs x hx
    exact ⟨u,m,eq.symm⟩)

theorem straight_misses_retained_marks {C : MarkedCrossingChart E} (W : C.AccessibleSlice E.b ∅)
    {M : Set Space} (witnesses : ∀ x∈M, ∃ u∈E.D.retainedParams E.b, x=K.curve u ∧
      u∉({E.a,(E.D.cut C.i).1,(E.D.cut C.i).2,E.b} : Set ℝ)) :
    ∀ e, Disjoint (C.physicalPath E.b e).straight M := by
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  obtain ⟨_,Lp,pb,bq,qR,Ra⟩ := E.times
  have Lb := Lp.trans pb
  have rb := rL.trans Lb
  have ba := (bq.trans qR).trans Ra
  have inj : InjOn K.curve (Icc E.a E.b) := by
    intro u hu v hv eq
    rcases lt_trichotomy u v with h|h|h
    · exact False.elim ((curve_distinct_short K h (by linarith [hu.1,hv.2])).symm eq)
    · exact h
    · exact False.elim ((curve_distinct_short K h (by linarith [hu.2,hv.1])) eq)
  intro e
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,hk,rfl⟩ member
  obtain ⟨u,kept,hit,away⟩ := witnesses _ member
  have al' : (E.D.cut C.i).1∈Icc E.a E.b := ⟨al.le,(li.trans (ir.trans rb)).le⟩
  have rb' : (E.D.cut C.i).2∈Icc E.a E.b := ⟨(al.trans (li.trans ir)).le,rb.le⟩
  have ab := al'.1.trans al'.2
  have leftA := left_mem_Icc.mpr ab
  have rightB := right_mem_Icc.mpr ab
  have neq (z) (hz : z∈Icc E.a E.b) (bad : z∈({E.a,(E.D.cut C.i).1,(E.D.cut C.i).2,E.b} : Set ℝ)) :
      K.curve z≠K.curve u := fun eq => away ((inj hz kept.1 eq) ▸ bad)
  rcases hk.1.eq_or_lt with eq|pos
  · subst k; cases e
    · exact neq E.a leftA (by simp) (by simpa [physicalPath,edge] using! hit)
    · exact neq E.b rightB (by simp) (by simpa [physicalPath,edge] using! hit)
  rcases hk.2.eq_or_lt with eq|lt
  · subst k; cases e
    · exact neq _ al' (by simp) (by simpa [physicalPath,edge] using! hit)
    · exact neq _ rb' (by simp) (by simpa [physicalPath,edge] using! hit)
  have uk : u≤(E.D.cut C.i).1 ∨ (E.D.cut C.i).2≤u := by
    simpa only [mem_Ioo,not_and_or,not_lt] using! kept.2 C.i C.site
  have src : K.curve u∈C.sourcePieces E.b := uk.elim
    (fun m => Or.inl ⟨u,⟨kept.1.1,m⟩,rfl⟩) (fun m => Or.inr ⟨u,⟨m,kept.1.2⟩,rfl⟩)
  let P := C.physicalPath E.b e
  have swept := straight_in_triangle P.cutFoot P.endPoint P.cutPoint (u:=k) ⟨pos,lt⟩
  rw [hit] at swept
  cases e
  · exact Set.disjoint_left.mp W.early.strip₁ swept (.inl (.inl src))
  · exact Set.disjoint_left.mp W.late.strip₁ swept (.inl (.inl src))

end
end Trefoil.Tangle.MarkedCrossingChart

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
open Tangle.MarkedCrossingChart

theorem accessible_smoothing_realized_by_source_cut {K : AnalyticKnot}
    (knotted : ¬IsUnknot (range K.curve)) (E : CrossingWindow K) (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, C.AccessibleSlice E.b ∅ →
      ∀ᶠ s in 𝓝 E.b, C.AccessibleSlice s ∅ →
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)), ∃ G : GoodCut K,
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
          H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
          (∀ j∈E.D.sites.erase C.i,
            H 1 (K.curve (E.D.cut j).1)=K.curve (E.D.cut j).1 ∧
            H 1 (K.curve (E.D.cut j).2)=K.curve (E.D.cut j).2) ∧
          ∀ e (u : Time),
            H 1 (privateSidePoint K p e (u.val/4))=edge (C.physicalPath s e).endPoint (C.physicalPath s e).returnFoot u.val ∧
            H 1 (privateSidePoint K p e ((2-u.val)/4))=C.endCap s (MarkedCrossingChart.face e) u ∧
            H 1 (privateSidePoint K p e ((1+u.val)/2))=edge (C.physicalPath s e).cutFoot (C.physicalPath s e).cutPoint u.val := by
  obtain ⟨C,use⟩ := private_cut_realization_of_accessible_slices knotted E F
  refine ⟨C,?_⟩
  intro center
  have Lb := E.times.2.1.trans E.times.2.2.1
  have ready := use C.spectatorSourceEnds (sourceEnds_finite C).isClosed
    (straight_misses_retained_marks center (C.kept_source_end Lb.le)) (center.protect_source_ends Lb.le)
  filter_upwards [ready,eventually_gt_nhds Lb] with s realizes after
  intro slice
  apply (realizes (slice.protect_source_ends after.le)).mono
  rintro p ⟨G,cut,H,cf,ci,z,fix,left,right,arms⟩
  refine ⟨G,cut,H,cf,ci,z,left,right,?_,arms⟩
  intro j hj
  exact ⟨fix _ (mem_iUnion₂.mpr ⟨j,hj,Or.inl rfl⟩),fix _ (mem_iUnion₂.mpr ⟨j,hj,Or.inr rfl⟩)⟩

end Trefoil.OneHole.Extraction
