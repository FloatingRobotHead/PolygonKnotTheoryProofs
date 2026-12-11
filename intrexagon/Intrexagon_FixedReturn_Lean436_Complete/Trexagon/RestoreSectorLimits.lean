import TrexagonCompat
import PhysicalEventApproximation
import Trefoil.OrientedSmoothing
import Mathlib.Analysis.Normed.Module.Convex

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

noncomputable def sector (X A P : Space) :=
  ⋃ h ∈ Icc (0:ℝ) 1, Tangle.cornerArc X A P h '' Icc (-1:ℝ) 1

private theorem sector_subset {X A P : Space} {S : Set Space} (c : Convex ℝ S)
    (x : X ∈ S) (a : A ∈ S) (p : P ∈ S) : sector X A P ⊆ S := by
  rw [sector,Tangle.corner_sweep]
  rintro _ ⟨u,v,hu,hv,uv,rfl⟩
  let w : Fin 3 → ℝ := ![1-u-v,u,v]
  let z : Fin 3 → Space := ![X,A,P]
  have pos (i : Fin 3) : 0 ≤ w i := by
    fin_cases i
    · change 0 ≤ 1-u-v; linarith
    · exact hu
    · exact hv
  have inS (i : Fin 3) : z i ∈ S := by
    fin_cases i
    · exact x
    · exact a
    · exact p
  have h := c.sum_mem (t := Finset.univ) (w := w) (z := z) (fun i _ => pos i)
    (by simp [Fin.sum_univ_three,w]; ring) (fun i _ => inS i)
  rw [Fin.sum_univ_three] at h
  convert! h using 1
  change X+u • (A-X)+v • (P-X)=(1-u-v) • X+u • A+v • P
  module

theorem localized_sector_limits (K : AnalyticKnot) (a t i : ℝ) {d : ℝ} (dp : 0<d) :
    ∃ ε>0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∀ v∈Icc (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      sector X (K.curve E.a) P ⊆ cthickening d (segment ℝ (K.curve a) (K.curve i)) ∧
      sector X (K.curve E.b) Q ⊆ cthickening d (segment ℝ (K.curve t) (K.curve i)) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨δ,pos,near⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x:=t)) d dp
  let ε := min δ d
  refine ⟨ε,lt_min pos dp,?_⟩
  intro E h v hv
  dsimp only
  have close (z : Space) (hz : z∈E.D.room i) : dist z (K.curve i) ≤ d :=
    (h.support i hz).le.trans (min_le_right δ d)
  have active := h.active.1
  obtain ⟨_,li,ir,_⟩ := E.D.order i active
  have inside := E.D.localArc i active
  have cp := close _ (inside ⟨_,⟨le_rfl,(li.trans ir).le⟩,rfl⟩)
  have cq := close _ (inside ⟨_,⟨(li.trans ir).le,le_rfl⟩,rfl⟩)
  have cx := close _ (E.D.localEdge i active ⟨_,hv,rfl⟩)
  have bnd : dist E.b t < δ := by
    obtain ⟨_,LP,Pb,bQ,QR,_⟩ := E.times
    obtain ⟨lo,_,_,hi⟩ := h.bracket
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [show ε ≤ δ from min_le_left ..]
  have thick (q r : Space) {z : Space} (hd : dist z r≤d) :
      z ∈ cthickening d (segment ℝ q r) :=
    mem_cthickening_of_dist_le z r d _ (right_mem_segment ..) hd
  have aIn : K.curve E.a ∈ cthickening d (segment ℝ (K.curve a) (K.curve i)) := by
    rw [h.anchor]; exact self_subset_cthickening _ (left_mem_segment ..)
  refine ⟨sector_subset ((convex_segment ..).cthickening d) (thick _ _ cx)
    aIn (thick _ _ cp),
    sector_subset ((convex_segment ..).cthickening d) (thick _ _ cx) ?_ (thick _ _ cq)⟩
  exact mem_cthickening_of_dist_le _ (K.curve t) d _ (left_mem_segment ..) (near bnd).le

theorem localized_sectors_avoid_remote_source (K : AnalyticKnot) {a t i : ℝ}
    (site : i ∈ physicalSites K a t) {W : Set Space} (op : IsOpen W)
    (start : K.curve a ∈ W) (stop : K.curve t ∈ W)
    (cover : ∀ j∈physicalSites K a t, K.curve j ∈ W) :
    ∃ ε>0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∀ v∈Icc (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      Disjoint (sector X (K.curve E.a) P ∪ sector X (K.curve E.b) Q)
        ((K.curve '' Icc E.a E.b) \ W) := by
  let chord := segment ℝ (K.curve a) (K.curve t)
  let remote := (K.curve '' Icc a t) \ W
  have c := (K.analytic.contDiff (n:=1)).continuous
  have rc : IsCompact remote := (isCompact_Icc.image c).inter_right op.isClosed_compl
  have dis : Disjoint chord remote := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨⟨s,hs,rfl⟩,out⟩
    change K.curve s ∈ segment ℝ _ _ at hy
    rw [segment_eq_image] at hy
    obtain ⟨z,hz,eq⟩ := hy
    change edge (K.curve a) (K.curve t) z=K.curve s at eq
    rcases eq_or_lt_of_le hs.1 with e|as'
    · exact out (e ▸ start)
    rcases eq_or_lt_of_le hs.2 with e|st
    · exact out (e ▸ stop)
    rcases eq_or_lt_of_le hz.1 with e|z0
    · exact out (by simpa [←eq,←e,edge] using! start)
    rcases eq_or_lt_of_le hz.2 with e|z1
    · exact out (by simpa [←eq,e,edge] using! stop)
    exact out (cover s ⟨⟨as',st⟩,z,⟨z0,z1⟩,eq.symm⟩)
  have cc : IsCompact chord := by
    rw [show chord = edge (K.curve a) (K.curve t) '' Icc (0:ℝ) 1 from segment_eq_image ..]
    exact isCompact_Icc.image (by unfold edge; fun_prop)
  obtain ⟨d,dp,gap⟩ := dis.exists_cthickenings cc rc.isClosed
  obtain ⟨ε,ep,bounds⟩ := localized_sector_limits K a t i dp
  obtain ⟨δ,δp,tube⟩ := Metric.mem_nhds_iff.mp ((op.preimage c).mem_nhds stop)
  refine ⟨min ε δ,lt_min ep δp,?_⟩
  intro E h v hv
  dsimp only
  obtain ⟨s₁,s₂⟩ := bounds E (h.mono (min_le_left ..)) v hv
  have Ki : K.curve i ∈ chord := by
    obtain ⟨z,hz,e⟩ := site.2
    change K.curve i∈segment ℝ _ _
    rw [segment_eq_image]
    exact ⟨z,Ioo_subset_Icc_self hz,e.symm⟩
  have cs : Convex ℝ chord := convex_segment ..
  have le₁ := cs.segment_subset (left_mem_segment ..) Ki
  have le₂ := cs.segment_subset (right_mem_segment ..) Ki
  apply gap.mono (union_subset (s₁.trans (cthickening_subset_of_subset d le₁))
    (s₂.trans (cthickening_subset_of_subset d le₂)))
  apply Subset.trans _ (self_subset_cthickening remote)
  rintro _ ⟨⟨s,hs,rfl⟩,out⟩
  refine ⟨⟨s,⟨h.anchor ▸ hs.1,?_⟩,rfl⟩,out⟩
  apply le_of_not_gt
  intro ts
  apply out
  apply tube
  change dist s t<δ
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ts)]
  obtain ⟨_,_,_,bQ,QR,_⟩ := E.times
  linarith [h.bracket.2.2.2,hs.2,min_le_right ε δ]

end Trefoil.OneHole.Extraction
