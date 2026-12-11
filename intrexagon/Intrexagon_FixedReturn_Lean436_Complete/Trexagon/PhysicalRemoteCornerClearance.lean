import TrexagonCompat
import PhysicalRemoteSectorMargin
import AsymmetricCorner
import Mathlib.Analysis.Normed.Module.Convex

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter Metric Tangle
open scoped Topology

private theorem edge_in_convex {C : Set Space} (conv : Convex ℝ C) {X Y : Space}
    (xx : X ∈ C) (yy : Y ∈ C) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    edge X Y v ∈ C := conv xx yy (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel _ _)

private theorem corner_in_convex {C : Set Space} (conv : Convex ℝ C) {X A P : Space}
    (x : X ∈ C) (a : A ∈ C) (p : P ∈ C) {m n : ℝ}
    (hm : m ∈ Ioo (0:ℝ) 1) (hn : n ∈ Ioo (0:ℝ) 1) :
    asymmetricCorner X A P m n '' Icc (-1:ℝ) 1 ⊆ C := by
  rw [asymmetricCorner_trace hm hn]
  rintro _ ((⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩)
  · exact edge_in_convex conv x a ⟨hm.1.le.trans hv.1,hv.2⟩
  · exact edge_in_convex conv (edge_in_convex conv x a (Ioo_subset_Icc_self hm))
      (edge_in_convex conv x p (Ioo_subset_Icc_self hn)) hv
  · exact edge_in_convex conv x p ⟨hn.1.le.trans hv.1,hv.2⟩

theorem physical_remote_corner_clearance (K : AnalyticKnot) {a t j lo hi p : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exp : Exposed K a)
    (order : Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t))
    (before : lo < j) (after : j < hi) (al : a ≤ lo) (htop : hi ≤ t)
    (hp : p ∈ Ioo (0:ℝ) 1) (hit : K.curve j-K.curve t=p • PhysicalWall.axis K a t) :
    ∃ δ>0, ∀ l r b : ℝ, dist l j < δ → dist r j < δ → dist b t < δ →
      ∀ {v m n m' n' : ℝ}, v ∈ Icc (0:ℝ) 1 →
        m ∈ Ioo (0:ℝ) 1 → n ∈ Ioo (0:ℝ) 1 → m' ∈ Ioo (0:ℝ) 1 → n' ∈ Ioo (0:ℝ) 1 →
        let x := edge (K.curve l) (K.curve r) v
        let early := asymmetricCorner x (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1
        let late := asymmetricCorner x (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1
        Disjoint (AlignedCut.sweep (K.curve b) late) (K.curve '' Icc a lo) ∧
        Disjoint (AlignedCut.sweep (K.curve b) (K.curve '' Icc hi b)) early := by
  obtain ⟨ε,ep,margin⟩ := PhysicalWall.remote_sector_margin K ha ht exp order before after al htop hp hit
  obtain ⟨δ,dp,stable⟩ := Metric.eventually_nhds_iff.mp margin
  have ck := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨η,et,nearJ⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x:=j)) ε ep
  obtain ⟨μ,mp,nearT⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x:=t)) ε ep
  refine ⟨min δ (min η μ),lt_min dp (lt_min et mp),?_⟩
  intro l r b hl hr hb v m n m' n' hv hm hn hm' hn'
  dsimp only
  have inJ {z : ℝ} (hz : dist z j < min δ (min η μ)) (A : Space) :
      K.curve z ∈ cthickening ε (segment ℝ A (K.curve j)) :=
    mem_cthickening_of_dist_le _ (K.curve j) ε _ (right_mem_segment ..)
      (nearJ (hz.trans_le ((min_le_right ..).trans (min_le_left ..)))).le
  have bIn : K.curve b ∈ cthickening ε (segment ℝ (K.curve t) (K.curve j)) :=
    mem_cthickening_of_dist_le _ (K.curve t) ε _ (left_mem_segment ..)
      (nearT (hb.trans_le ((min_le_right ..).trans (min_le_right ..)))).le
  have aIn : K.curve a ∈ cthickening ε (segment ℝ (K.curve a) (K.curve j)) :=
    self_subset_cthickening _ (left_mem_segment ..)
  have cv (A : Space) := (convex_segment A (K.curve j)).cthickening ε
  have xIn (A : Space) := edge_in_convex (cv A) (inJ hl A) (inJ hr A) hv
  obtain ⟨one,two⟩ := stable (hb.trans_le (min_le_left ..))
  refine ⟨one.mono_left ?_,two.mono_right
    (corner_in_convex (cv _) (xIn _) aIn (inJ hl _) hm hn)⟩
  rintro _ ⟨u,hu,y,hy,rfl⟩
  exact edge_in_convex (cv _) bIn
    (corner_in_convex (cv _) (xIn _) bIn (inJ hr _) hm' hn' hy) hu

end Trefoil.OneHole.Extraction.DirectAligned
