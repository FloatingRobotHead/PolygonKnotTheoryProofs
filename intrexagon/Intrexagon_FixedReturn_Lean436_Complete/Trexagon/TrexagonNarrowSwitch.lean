import TrexagonCompat
import TrexagonSlabArcs
import TrexagonDirectProfileNarrowing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Trefoil.DirectSlab
open Set Filter Metric
open scoped Topology
noncomputable section

def displaced (src : ℝ → Space) (normal : Space) (mask : ℝ → ℝ) (d t : ℝ) : Space :=
  src t + (d * mask t) • normal

theorem stable_normal_window {chart : Cylinder ≃ₜ Space} {a b : ℝ}
    (src : ℝ → Space) (normal : Space) (mask : ℝ → ℝ)
    (ws : MonotoneWindow chart src a b)
    (cm : ContDiff ℝ 1 mask)
    {K : Set ℝ} (compact : IsCompact K) (supp : Function.support mask ⊆ K)
    (inner : K ⊆ Ioo ws.lo ws.hi)
    (atSlab : ∀ t ∈ K, height chart (src t) ∈ Ioo a b)
    {O : Set Space} (op : IsOpen O) (room : MapsTo src (Icc ws.lo ws.hi) O)
    (L : Space →L[ℝ] ℝ) (offset : ℝ) (affine : ∀ x ∈ O, height chart x = L x + offset)
    (smooth : ContDiff ℝ 1 src)
    (pos : ∀ t ∈ Icc ws.lo ws.hi, 0 < L (deriv src t)) :
    ∀ᶠ d : ℝ in 𝓝 0,
      Nonempty (MonotoneWindow chart (displaced src normal mask d) a b) ∧
      ∀ t ∈ K, height chart (displaced src normal mask d t) ∈ Ioo a b := by
  let edit := displaced src normal mask
  have joint : Continuous (fun z : ℝ × ℝ => edit z.1 z.2) :=
    (smooth.continuous.comp continuous_snd).add
      ((continuous_fst.mul (cm.continuous.comp continuous_snd)).smul continuous_const)
  have zero (t : ℝ) : edit 0 t = src t := by simp [edit,displaced]
  have nearRoom : ∀ᶠ d : ℝ in 𝓝 0, ∀ t ∈ Icc ws.lo ws.hi, edit d t ∈ O := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact joint.continuousAt.eventually (op.mem_nhds (show edit 0 t ∈ O by rw [zero]; exact room ht))
  have nearHeight : ∀ᶠ d : ℝ in 𝓝 0, ∀ t ∈ K, height chart (edit d t) ∈ Ioo a b := by
    apply compact.eventually_forall_of_forall_eventually
    intro t ht
    exact ((continuous_fst.comp chart.symm.continuous).comp joint).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show height chart (edit 0 t) ∈ Ioo a b by rw [zero]; exact atSlab t ht))
  have ds (t : ℝ) : HasDerivAt src (deriv src t) t :=
    (smooth.differentiable (by norm_num) t).hasDerivAt
  have dm (t : ℝ) : HasDerivAt mask (deriv mask t) t :=
    (cm.differentiable (by norm_num) t).hasDerivAt
  let base (t : ℝ) := L (src t) + offset
  have db (t : ℝ) : HasDerivAt base (L (deriv src t)) t :=
    (L.hasFDerivAt.comp_hasDerivAt t (ds t)).add_const _
  obtain ⟨δ,dp,mono⟩ := DirectNarrowing.uniform_narrow_height ws.interval (L normal)
    (fun t _ => db t) (fun t _ => dm t)
    (L.continuous.comp (smooth.continuous_deriv (by norm_num))).continuousOn
    (cm.continuous_deriv (by norm_num)).continuousOn pos
  have small : ∀ᶠ d : ℝ in 𝓝 0, |d| < δ :=
    (Metric.eventually_nhds_iff).mpr ⟨δ,dp,fun {d} h => by simpa [Real.dist_eq] using! h⟩
  have off (d t : ℝ) (ht : t ∉ Ioo ws.lo ws.hi) : edit d t = src t := by
    have zeroMask : mask t = 0 := by
      by_contra ne
      exact ht (inner (supp ne))
    simp [edit,displaced,zeroMask]
  filter_upwards [nearRoom,nearHeight,small] with d inside onHeight hd
  have atL := off d ws.lo (fun h => (lt_irrefl _) h.1)
  have atR := off d ws.hi (fun h => (lt_irrefl _) h.2)
  refine ⟨⟨⟨ws.lo,ws.hi,ws.interval,ws.within,?_,?_,?_⟩⟩,onHeight⟩
  · apply (mono d hd).2.congr
    intro t ht
    change base t + d * mask t * L normal = height chart (edit d t)
    rw [affine _ (inside t ht)]
    simp only [base,edit,displaced,map_add,map_smul,smul_eq_mul]
    ring
  · change height chart (edit d ws.lo) ≤ a ∧ b ≤ height chart (edit d ws.hi)
    rw [atL,atR]
    exact ws.covers
  · intro t ht level
    by_cases here : t ∈ Ioo ws.lo ws.hi
    · exact Ioo_subset_Icc_self here
    · apply ws.localizes t ht
      rw [← off d t here]
      exact level

theorem narrow_switch_for_mask {chart : Cylinder ≃ₜ Space} {a b site : ℝ} (ab : a ≤ b)
    (src ret : ℝ → Space) (normal : Space)
    (ws : MonotoneWindow chart src a b) (wr : MonotoneWindow chart ret a b)
    (smooth : ContDiff ℝ 1 src) (cr : ContinuousOn ret (Icc 0 1))
    (Q : ℝ → ℝ) (smoothQ : ContDiff ℝ 1 Q)
    {K W : Set ℝ} (compact : IsCompact K) (supp : Function.support Q ⊆ K)
    (smallSupport : K ⊆ W ∩ Ioo ws.lo ws.hi ∩ (fun t => height chart (src t)) ⁻¹' Ioo a b)
    (atSite : Q site = 1)
    (normalChart : ∀ t ∈ W, ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ,
      src t + k • normal = ret s → k = 0)
    (unique : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      src t = ret s → height chart (ret s) ∈ Icc a b → t = site)
    {O : Set Space} (op : IsOpen O) (room : MapsTo src (Icc ws.lo ws.hi) O)
    (L : Space →L[ℝ] ℝ) (offset : ℝ) (affine : ∀ x ∈ O, height chart x = L x + offset)
    (pos : ∀ t ∈ Icc ws.lo ws.hi, 0 < L (deriv src t)) :
    ∀ᶠ d : ℝ in 𝓝 0, d ≠ 0 →
      AmbientIsotopic (ret '' Icc 0 1 ∪ displaced src normal Q d '' Icc 0 1)
        (ret '' Icc 0 1 ∪ displaced src normal Q (-d) '' Icc 0 1) := by
  have near := stable_normal_window src normal Q ws smoothQ compact
    supp (fun t ht => (smallSupport ht).1.2) (fun t ht => (smallSupport ht).2)
    op room L offset affine smooth pos
  have negMap : Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using! (show Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 (-0)) from continuous_neg.continuousAt)
  filter_upwards [near,negMap.eventually near] with d hd hn
  intro dn
  let arc := displaced src normal Q
  have counts (k : ℝ) (kn : k ≠ 0) (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
      (meet : ret s = arc k t) : height chart (ret s) ∉ Icc a b := by
    intro level
    by_cases off : Q t = 0
    · have eq : src t = ret s := by simpa [arc,displaced,off] using! meet.symm
      rw [unique t ht s hs eq level,atSite] at off
      exact one_ne_zero off
    · have localQ := (smallSupport (supp (show t ∈ Function.support Q from off))).1.1
      exact (mul_ne_zero kn off) (normalChart t localQ s hs (k*Q t) meet.symm)
  have cont (k : ℝ) : Continuous (arc k) :=
    smooth.continuous.add ((continuous_const.mul smoothQ.continuous).smul continuous_const)
  apply monotone_arc_comparison chart ab ret (arc d) (arc (-d)) cr
    (cont d).continuousOn (cont (-d)).continuousOn wr hd.1.some hn.1.some
  · intro s hs t ht h
    exact h.elim (counts d dn s t hs ht) (counts (-d) (neg_ne_zero.mpr dn) s t hs ht)
  · intro t _ ne
    have qne : Q t ≠ 0 := by
      intro z
      exact ne (by simp [arc,displaced,z])
    have mem := supp (show t ∈ Function.support Q from qne)
    exact ⟨hd.2 t mem,hn.2 t mem⟩

theorem narrow_switch_at_contact {chart : Cylinder ≃ₜ Space} {a b site : ℝ} (ab : a ≤ b)
    (src ret : ℝ → Space) (normal : Space)
    (ws : MonotoneWindow chart src a b) (wr : MonotoneWindow chart ret a b)
    (smooth : ContDiff ℝ 1 src) (cr : ContinuousOn ret (Icc 0 1))
    (siteInside : site ∈ Ioo ws.lo ws.hi) (siteHeight : height chart (src site) ∈ Ioo a b)
    {W : Set ℝ} (allowed : W ∈ 𝓝 site)
    (normalChart : ∀ t ∈ W, ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ,
      src t + k • normal = ret s → k = 0)
    (unique : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      src t = ret s → height chart (ret s) ∈ Icc a b → t = site)
    {O : Set Space} (op : IsOpen O) (room : MapsTo src (Icc ws.lo ws.hi) O)
    (L : Space →L[ℝ] ℝ) (offset : ℝ) (affine : ∀ x ∈ O, height chart x = L x + offset)
    (pos : ∀ t ∈ Icc ws.lo ws.hi, 0 < L (deriv src t)) :
    ∃ Q : ContDiffBump site, tsupport Q ⊆ W ∧
      ∀ᶠ d : ℝ in 𝓝 0, d ≠ 0 →
        AmbientIsotopic (ret '' Icc 0 1 ∪ displaced src normal Q d '' Icc 0 1)
          (ret '' Icc 0 1 ∪ displaced src normal Q (-d) '' Icc 0 1) := by
  let V := W ∩ Ioo ws.lo ws.hi ∩ (fun t => height chart (src t)) ⁻¹' Ioo a b
  have cc : Continuous (fun t => height chart (src t)) :=
    (continuous_fst.comp chart.symm.continuous).comp smooth.continuous
  have nb : V ∈ 𝓝 site := inter_mem (inter_mem allowed (isOpen_Ioo.mem_nhds siteInside))
    (cc.continuousAt.eventually (isOpen_Ioo.mem_nhds siteHeight))
  obtain ⟨r,rp,closed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  let Q : ContDiffBump site := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have smallSupport : tsupport Q ⊆ V := by rw [Q.tsupport_eq]; exact closed
  have compact : IsCompact (tsupport Q) := by rw [Q.tsupport_eq]; exact isCompact_closedBall _ _
  have atSite : Q site = 1 :=
    Q.one_of_mem_closedBall (mem_closedBall_self Q.rIn_pos.le)
  exact ⟨Q,fun t ht => (smallSupport ht).1.1,
    narrow_switch_for_mask ab src ret normal ws wr smooth cr Q Q.contDiff compact
      subset_closure smallSupport atSite normalChart unique op room L offset affine pos⟩

end
end Trefoil.DirectSlab
