import TrexagonCompat
import FocusCasesAligned
import PhysicalWallFixedEvent

namespace Trefoil.FocusCases
open Set Filter Metric
open scoped Topology
open PhysicalWall OneHole OneHole.Extraction
open private event_marks_recur event_cuts from PhysicalWallFixedEvent

private theorem fixed_event_protected_splittings_of_aligned {K : AnalyticKnot} {a t i : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHexagon : ¬HasTrefoilHexagon K)
    (aligned : Aligned (source K a t) (axis K a t))
    (site : i ∈ physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∃ p ∈ Ioo (0:ℝ) 1, K.curve i-K.curve t = p • axis K a t ∧
      ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
        dist (eventMarks E i) ((a,i),(i,t)) < ρ ∧
        ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z := by
  obtain ⟨x,hx,eq⟩ := site.2
  let u := (t-i)/(t-a)
  have dp := sub_pos.mpr ht.1
  have hu : u ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr site.1.2) dp,
    (div_lt_one dp).mpr (by linarith [site.1.1])⟩
  have mark : (1-u)*t+u*a = i := by
    dsimp [u]
    field_simp [dp.ne'] <;> ring
  have hp : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have pure : K.curve i-K.curve t = (1-x) • axis K a t := by
    rw [eq]
    unfold axis edge
    module
  have inc : source K a t u = (1-x) • axis K a t := by
    simpa [source,mark] using! pure
  obtain ⟨eps,ep,prot⟩ := nearby_private_protection K ha ht exposed aligned hu hp inc
  dsimp only at prot
  rw [mark] at prot
  have swap : Continuous (fun z : Marks => (z.2,z.1)) :=
    continuous_snd.prodMk continuous_fst
  have safe : ∀ᶠ z : Marks in 𝓝 ((a,i),(i,t)), Protected K a t (1-x) eps z :=
    (swap.continuousAt (x:=((a,i),(i,t)))).eventually prot
  obtain ⟨U,subset,ou,mem⟩ := _root_.mem_nhds_iff.mp safe
  refine ⟨1-x,hp,pure,eps,ep,?_⟩
  intro ρ rp
  obtain ⟨E,loc,near⟩ := event_marks_recur knotted site windows
    (inter_mem (ou.mem_nhds mem) (ball_mem_nhds _ rp)) (lt_min rp ep)
  refine ⟨E,loc,near.2,?_⟩
  have again : ∀ᶠ z : Marks in 𝓝 (eventMarks E i), Protected K a t (1-x) eps z :=
    mem_of_superset (ou.mem_nhds near.1) subset
  apply ((event_cuts knotted loc).and_eventually again).mono
  rintro z ⟨⟨G,cut⟩,safe⟩
  exact ⟨⟨G,cut⟩,safe,every_spectator_edit_splits ha site loc
    (min_le_right ..) aligned pure safe cut noHexagon⟩

end Trefoil.FocusCases

namespace Trefoil.FocusCases.FocalEndpointGeometry
open Set Filter Metric
open scoped Topology
open PhysicalWall OneHole OneHole.Extraction

theorem fixed_event_protected_splittings {K : AnalyticKnot} {a t i : ℝ}
    (D : FocalEndpointGeometry K a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHexagon : ¬HasTrefoilHexagon K)
    (site : i ∈ physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∃ p ∈ Ioo (0:ℝ) 1, K.curve i-K.curve t = p • axis K a t ∧
      ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
        dist (eventMarks E i) ((a,i),(i,t)) < ρ ∧
        ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z :=
  Trefoil.FocusCases.fixed_event_protected_splittings_of_aligned ha ht exposed knotted noHexagon
    (D.aligned ha ht noHexagon) site windows

end Trefoil.FocusCases.FocalEndpointGeometry

namespace Trefoil.FocusCases.FocalInteriorGeometry
open Set Filter Metric PhysicalWall OneHole OneHole.Extraction
open scoped Topology

theorem protected_spectators {K : AnalyticKnot} {a t c u p : ℝ}
    (D : FocalInteriorGeometry K a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    ∃ eps>0, ∀ center : Space, ‖center‖ ≤ eps →
      Disjoint (sweep center (cthickening eps
        (leftLoop (source K a t) (axis K a t) u p)))
        (cthickening eps (sites K a t (Ioc p 1))) ∧
      Disjoint (sweep center (cthickening eps (sites K a t (Ico 0 p))))
        (cthickening eps (rightLoop (source K a t) (axis K a t) u p)) :=
  PhysicalWall.protected_spectators K ha ht exposed (D.aligned ha ht noHexagon)
    hu hp hit

theorem fixed_event_protected_splittings {K : AnalyticKnot} {a t c i : ℝ}
    (D : FocalInteriorGeometry K a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHexagon : ¬HasTrefoilHexagon K)
    (site : i ∈ physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∃ p ∈ Ioo (0:ℝ) 1, K.curve i-K.curve t = p • axis K a t ∧
      ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
        dist (eventMarks E i) ((a,i),(i,t)) < ρ ∧
        ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z :=
  Trefoil.FocusCases.fixed_event_protected_splittings_of_aligned ha ht exposed knotted noHexagon
    (D.aligned ha ht noHexagon) site windows

end Trefoil.FocusCases.FocalInteriorGeometry
