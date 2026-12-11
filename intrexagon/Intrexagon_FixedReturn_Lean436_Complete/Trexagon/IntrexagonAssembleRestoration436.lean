import IntrexagonEventRestoration436
import IntrexagonFiniteRestoration436

/-!
# Restoration of the actual edited source traces

Restore every later cut and any selected earlier cuts by private graph motion.
The original event, marked crossing, and focus room remain fixed. Only the
unrestored earlier chords remain as spectators in the early trace.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

/-- Restoring a finite selected set of private cuts gives the exact trace
control used by the original-arc separating-sphere argument. -/
theorem assemble_restored_chord_traces
    {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (F : Finset ℝ) (subset : F ⊆ E.D.sites) (focus : C.i ∉ F)
    (allLater : E.D.laterSites C.i ⊆ F)
    (restorable : ∀ j∈F, ∃ g : Intrexagon.GraphCutData K E.a E.R j (E.D.room j) (E.D.cut j),
      Disjoint (Cap.graphChordTrack K.curve g.height (E.D.cut j).1 (E.D.cut j).2)
        (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)) :
    Nonempty (RestoredChordTraces C
      (⋃ j∈(E.D.earlierSites C.i \ F : Finset ℝ), cutEdge K (E.D.cut j))) := by
  classical
  let ret := edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1
  have closedRet : IsClosed ret := (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  have eachMotion (j : F) : ∃ J : Space ≃ₜ Space,
      (∀ s∈Icc E.a E.R, s∉Ioo (E.D.cut j).1 (E.D.cut j).2 → J (K.curve s)=K.curve s) ∧
      (∀ x∉E.D.room j, J x=x) ∧ (∀ᶠ x in 𝓝ˢ ret, J x=x) ∧
      J '' cutEdge K (E.D.cut j)=cutArc K (E.D.cut j) := by
    obtain ⟨g,clear⟩ := restorable j j.property
    have order := E.D.order j (subset j.property)
    exact restore_graph_cut_off_track g (order.2.1.trans order.2.2.1) closedRet clear
  choose J retained outside near images using eachMotion
  have fixesOther (i : F) {j : ℝ} (hj : j∈E.D.sites) (different : (i:ℝ) ≠ j)
      {x : Space} (hx : x∈E.D.room j) : J i x=x := by
    apply outside i x
    intro hi
    exact Set.disjoint_left.mp (E.D.apart (subset i.property) hj different) hi hx
  let original := K.curve '' {s∈Icc E.a E.R | ∀ j∈F, s∉Ioo (E.D.cut j).1 (E.D.cut j).2}
  let kept := ⋃ j∈(E.D.sites \ F : Finset ℝ), cutEdge K (E.D.cut j)
  let fixed := (original ∪ E.D.room C.i) ∪ kept
  have fixes (i : F) : ∀ x∈fixed, J i x=x := by
    rintro x ((⟨s,⟨hs,miss⟩,rfl⟩|room)|chord)
    · exact retained i s hs (miss i i.property)
    · exact fixesOther i C.site (fun eq => focus (eq ▸ i.property)) room
    · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp chord
      obtain ⟨jsite,jfree⟩ := Finset.mem_sdiff.mp hj
      exact fixesOther i jsite (fun eq => jfree (eq ▸ i.property)) (E.D.localEdge j jsite hx)
  have other (i j : F) (different : i ≠ j) {x : Space}
      (hx : x∈cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j)) : J i x=x := by
    apply fixesOther i (subset j.property) (fun eq => different (Subtype.ext eq))
    exact hx.elim (fun h => E.D.localArc j (subset j.property) h)
      (fun h => E.D.localEdge j (subset j.property) h)
  obtain ⟨H,fixedH,nearH,imagesH,_⟩ := Intrexagon.FiniteRestoration.compose_private_restorations_near
    (Finset.univ : Finset F) (fun j => cutArc K (E.D.cut j))
    (fun j => cutEdge K (E.D.cut j)) J
    (fun i _ => fixes i) (fun i _ => near i)
    (fun i _ j _ different x hx => other i j different hx) (fun i _ => images i)
  have imageCut (j : ℝ) (hj : j∈F) : H '' cutEdge K (E.D.cut j)=cutArc K (E.D.cut j) :=
    imagesH ⟨j,hj⟩ (Finset.mem_univ _)
  have fixOriginal (s : ℝ) (hs : s∈Icc E.a E.R)
      (miss : ∀ j∈F, s∉Ioo (E.D.cut j).1 (E.D.cut j).2) : H (K.curve s)=K.curve s :=
    fixedH _ (.inl (.inl ⟨s,⟨hs,miss⟩,rfl⟩))
  have fixKept (j : ℝ) (hj : j∈E.D.sites) (free : j∉F) {x : Space}
      (hx : x∈cutEdge K (E.D.cut j)) : H x=x :=
    fixedH _ (.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,free⟩,hx⟩))
  have order := E.D.order C.i C.site
  have Lb : E.L<E.b := E.times.2.1.trans E.times.2.2.1
  have bR : E.b<E.R := E.times.2.2.2.1.trans E.times.2.2.2.2.1
  have LR : E.L<E.R := Lb.trans bR
  have earlyRetained (s : ℝ) (hs : s∈Icc E.a (E.D.cut C.i).1)
      (miss : ∀ j∈E.D.earlierSites C.i, s∉Ioo (E.D.cut j).1 (E.D.cut j).2) :
      H (K.curve s)=K.curve s := by
    apply fixOriginal s ⟨hs.1,hs.2.trans (order.2.1.trans (order.2.2.1.trans (order.2.2.2.trans LR))).le⟩
    intro j hj hit
    rcases lt_trichotomy j C.i with before|same|after
    · exact miss j (Finset.mem_filter.mpr ⟨subset hj,before⟩) hit
    · exact focus (same ▸ hj)
    · have apart := E.D.cut_interval_order C.site (subset hj) after
      linarith [hs.2,hit.1,order.2.1,order.2.2.1]
  have lateRetained (s : ℝ) (hs : s∈Icc (E.D.cut C.i).2 E.b)
      (miss : ∀ j∈E.D.laterSites C.i, s∉Ioo (E.D.cut j).1 (E.D.cut j).2) :
      H (K.curve s)=K.curve s := by
    apply fixOriginal s ⟨(order.1.trans (order.2.1.trans order.2.2.1)).le.trans hs.1,hs.2.trans bR.le⟩
    intro j hj hit
    rcases lt_trichotomy j C.i with before|same|after
    · have apart := E.D.cut_interval_order (subset hj) C.site before
      linarith [hs.1,hit.2,order.2.1,order.2.2.1]
    · exact focus (same ▸ hj)
    · exact miss j (Finset.mem_filter.mpr ⟨subset hj,after⟩) hit
  refine ⟨⟨H,?_,?_,?_,?_⟩⟩
  · intro v hv
    exact eventually_nhdsSet_iff_forall.mp nearH _ ⟨v,hv,rfl⟩
  · intro x hx
    exact fixedH x (.inl (.inr hx))
  · rintro _ ⟨x,hx,rfl⟩
    rw [E.D.editedSource_early_image C.site] at hx
    rcases hx with ⟨s,⟨hs,miss⟩,rfl⟩|chord
    · rw [earlyRetained s hs miss]
      exact .inl ⟨s,hs,rfl⟩
    · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp chord
      by_cases restored : j∈F
      · have im : H x∈cutArc K (E.D.cut j) := by
          rw [←imageCut j restored]
          exact mem_image_of_mem H hx
        obtain ⟨s,hs,eq⟩ := im
        have bounds := E.D.earlierSites_cut_bounds C.site j hj
        exact .inl ⟨s,⟨bounds.1.le.trans hs.1,hs.2.trans bounds.2.le⟩,eq⟩
      · rw [fixKept j (Finset.mem_filter.mp hj).1 restored hx]
        exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,restored⟩,hx⟩)
  · rintro _ ⟨x,hx,rfl⟩
    rw [E.D.editedSource_late_image C.site Lb.le] at hx
    rcases hx with ⟨s,⟨hs,miss⟩,rfl⟩|chord
    · rw [lateRetained s hs miss]
      exact ⟨s,hs,rfl⟩
    · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp chord
      have im : H x∈cutArc K (E.D.cut j) := by
        rw [←imageCut j (allLater hj)]
        exact mem_image_of_mem H hx
      obtain ⟨s,hs,eq⟩ := im
      have bounds := E.D.laterSites_cut_bounds C.site Lb.le j hj
      exact ⟨s,⟨bounds.1.le.trans hs.1,hs.2.trans bounds.2.le⟩,eq⟩

end
end Trefoil.OneHole.Extraction
