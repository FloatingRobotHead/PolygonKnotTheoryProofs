import TrexagonCompat
import TrexagonEightClearances
import TrexagonDirectAlignedEvent
import Trefoil.UniformEventCuts
import PhysicalWallCoordinates

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Metric Tangle PhysicalWall

theorem marked_cone_buffers {K : AnalyticKnot} {a t j : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (ex : Exposed K a)
    (ord : Aligned (source K a t) (axis K a t)) (site : j∈physicalSites K a t)
    (fan : Slide.SourceFan K a j) :
    ∃ δ>0, ∀ (E : Event K), LocalizedLoss K a t j δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        Disjoint (AlignedCut.sweep (K.curve E.b) (lateBuffer C))
          (closedArc K E.a (E.D.cut C.i).1 ∪ earlyBuffer C) ∧
        Disjoint (AlignedCut.sweep (K.curve E.b) (closedArc K (E.D.cut C.i).2 E.b))
          (earlyBuffer C) := by
  obtain ⟨q,hq,mark⟩ := site.2
  have hp : 1-q∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hq.2,sub_lt_self _ hq.1⟩
  have hit : K.curve j-K.curve t=(1-q) • axis K a t := by
    rw [mark]; unfold axis edge; module
  obtain ⟨ε,ep,d,dp,both⟩ := simultaneous_corner_buffers K ha ht site.1.1 site.1.2 ex ord fan hp hit
  obtain ⟨η,ηp,near⟩ := ProofBlocks.uniform_event_marks (K:=K) (i:=j) ht.2 dp
  refine ⟨min ε η,lt_min ep ηp,?_⟩
  intro E loc C
  have h := near E (loc.mono (min_le_right ..)) C.i C.site
  change max (max (dist E.a a) (dist (E.D.cut C.i).1 C.i))
    (max (dist (E.D.cut C.i).2 C.i) (dist E.b t)) < d at h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  have label := C.active_site_eq loc
  have hl : dist (E.D.cut C.i).1 j < d := by simpa only [label] using! (max_lt_iff.mp h₁).2
  have hr : dist (E.D.cut C.i).2 j < d := by simpa only [label] using! (max_lt_iff.mp h₂).1
  have rooms := actual_spectator_rooms ha site loc (min_le_left ..) ord hit
  have earlier : secants E (E.D.earlierSites C.i) ⊆ tube K a t (Ioc (1-q) 1) ε := by
    intro x hx
    obtain ⟨k,hk,he⟩ := mem_iUnion₂.mp hx
    obtain ⟨ks,lt⟩ := Finset.mem_filter.mp hk
    exact (rooms k ks).2 (label ▸ lt) (E.D.localEdge k ks he)
  have later : secants E (E.D.laterSites C.i) ⊆ tube K a t (Ico 0 (1-q)) ε := by
    intro x hx
    obtain ⟨k,hk,he⟩ := mem_iUnion₂.mp hx
    obtain ⟨ks,lt⟩ := Finset.mem_filter.mp hk
    exact (rooms k ks).1 (label ▸ lt) (E.D.localEdge k ks he)
  obtain ⟨_,li,ir,_⟩ := E.D.order C.i C.site
  obtain ⟨hv,hw,rv,rw',rv',rw''⟩ := C.central_fraction_bounds
  have frac {s : ℝ} (bound : C.radius<s) : C.radius/s∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (C.positive.trans bound),(div_lt_one (C.positive.trans bound)).mpr bound⟩
  obtain rfl : a = E.a := loc.anchor.symm
  have cp := C.crossing
  unfold earlyBuffer lateBuffer earlyCorner lateCorner
  exact both _ _ _ hl hr (max_lt_iff.mp h₂).2 (li.trans ir) hv hw cp
    (frac rw') (frac rv) (frac rw'') (frac rv') _ _ earlier later

end Trefoil.OneHole.Extraction.DirectAligned
