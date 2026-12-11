import TrexagonCompat
import TrexagonPinningBranches

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Filter Metric Topology
noncomputable section

structure EdgeWindow (F : SplitEdge) (V : XYZ ≃ₜ XYZ) (r α : ℝ) where
  lo : ℝ
  hi : ℝ
  before : lo < F.active
  after : F.active < hi
  within : Icc lo hi ⊆ Icc F.start F.finish
  core : ∀ s ∈ Icc lo hi, ‖(F.point s).2‖ < r
  increasing : StrictMonoOn (fun s => (V (F.point s)).1) (Icc lo hi)
  covers : (V (F.point lo)).1 ≤ -α ∧ α ≤ (V (F.point hi)).1
  localizes : ∀ s ∈ Icc F.start F.finish, (V (F.point s)).1 ∈ Icc (-α) α → s ∈ Icc lo hi

theorem EdgeWindow.shrink {F : SplitEdge} {V : XYZ ≃ₜ XYZ} {r α β : ℝ}
    (w : EdgeWindow F V r α) (smaller : β ≤ α) : Nonempty (EdgeWindow F V r β) :=
  ⟨{ w with
     covers := ⟨w.covers.1.trans (neg_le_neg smaller),smaller.trans w.covers.2⟩
     localizes := fun s hs ht => w.localizes s hs
       ⟨(neg_le_neg smaller).trans ht.1,ht.2.trans smaller⟩ }⟩

theorem exists_edge_window_inside (F : SplitEdge) {V : XYZ ≃ₜ XYZ} {r η : ℝ}
    (rp : 0 < r) (core : ∀ p, ‖p.2‖ ≤ r → (V p).1 = p.1+η*p.2.1)
    (negative : ∀ p ∈ F.early, p ≠ 0 → (V p).1 < 0)
    (positive : ∀ p ∈ F.late, p ≠ 0 → 0 < (V p).1)
    {W : Set ℝ} (wo : IsOpen W) (wa : F.active ∈ W)
    (mono : StrictMonoOn (fun s => (F.point s).1+η*(F.point s).2.1) W) :
    ∃ α > (0:ℝ), ∃ w : EdgeWindow F V r α,
      Icc w.lo w.hi ⊆ W ∩ Ioo F.start F.finish := by
  let h (s : ℝ) := (V (F.point s)).1
  have hc : ContinuousOn h (Icc F.start F.finish) :=
    (continuous_fst.comp V.continuous).continuousOn.comp F.continuous (mapsTo_univ _ _)
  have center : h F.active = 0 := by
    change (V (F.point F.active)).1 = 0
    rw [F.centered,core 0 (by simpa using! rp.le)]
    simp
  have centerMem : F.active ∈ Icc F.start F.finish := ⟨F.before.le,F.after.le⟩
  have pointCont := (F.continuous F.active centerMem).continuousAt (Icc_mem_nhds F.before F.after)
  have nr : ∀ᶠ s in 𝓝 F.active, ‖(F.point s).2‖ < r :=
    ((continuous_norm.comp continuous_snd).continuousAt.comp pointCont).eventually_lt
      continuousAt_const (by simpa [F.centered] using! rp)
  have near : ∀ᶠ s in 𝓝 F.active, s ∈ W ∧ s ∈ Ioo F.start F.finish ∧ ‖(F.point s).2‖ < r := by
    filter_upwards [wo.mem_nhds wa,Ioo_mem_nhds F.before F.after,nr] with s hw hs hr
    exact ⟨hw,hs,hr⟩
  obtain ⟨d,dp,all⟩ := Metric.eventually_nhds_iff.mp near
  let l := F.active-d/2
  let u := F.active+d/2
  have la : l < F.active := by dsimp [l]; linarith
  have au : F.active < u := by dsimp [u]; linarith
  have inside (s : ℝ) (hs : s ∈ Icc l u) : s ∈ W ∧ s ∈ Ioo F.start F.finish ∧ ‖(F.point s).2‖ < r := by
    apply all
    rw [Real.dist_eq,abs_lt]
    have sl := hs.1
    have su := hs.2
    dsimp [l,u] at sl su
    constructor <;> linarith
  have lev (s) (hs : s ∈ Icc l u) : h s = (F.point s).1+η*(F.point s).2.1 :=
    core _ (inside _ hs).2.2.le
  have inc : StrictMonoOn h (Icc l u) := by
    intro a ha b hb ab
    rw [lev _ ha,lev _ hb]
    exact mono (inside _ ha).1 (inside _ hb).1 ab
  have ca : F.active ∈ Icc l u := ⟨la.le,au.le⟩
  have lu := la.le.trans au.le
  have low := inc (left_mem_Icc.mpr lu) ca la
  have high := inc ca (right_mem_Icc.mpr lu) au
  rw [center] at low high
  let remote := (Icc F.start F.finish) ∩ (Ioo l u)ᶜ
  have cc : IsCompact remote := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have pos (s) (hs : s ∈ remote) : 0 < |h s| := by
    have ne : s ≠ F.active := fun eq => hs.2 (eq ▸ ⟨la,au⟩)
    have px : F.point s ≠ 0 := fun eq => ne (F.injective hs.1 centerMem (eq.trans F.centered.symm))
    apply abs_pos.mpr
    rcases le_total s F.active with before|after
    · exact (negative (F.point s) ⟨s,⟨hs.1.1,before⟩,rfl⟩ px).ne
    · exact (positive (F.point s) ⟨s,⟨after,hs.1.2⟩,rfl⟩ px).ne'
  obtain ⟨δ,hδ,rem⟩ := cc.exists_forall_le' (f := fun s => |h s|)
    ((continuous_abs.comp_continuousOn hc).mono inter_subset_left) pos
  let α := min (min (-(h l)) (h u)) (δ/2)
  have ap : 0 < α := lt_min (lt_min (neg_pos.mpr low) high) (half_pos hδ)
  refine ⟨α,ap,⟨l,u,la,au,fun s hs => ⟨(inside _ hs).2.1.1.le,(inside _ hs).2.1.2.le⟩,
    fun s hs => (inside _ hs).2.2,inc,?_,?_⟩,fun s hs => ⟨(inside _ hs).1,(inside _ hs).2.1⟩⟩
  · have left : α ≤ -(h l) := (min_le_left ..).trans (min_le_left ..)
    exact ⟨by change h l ≤ -α; linarith,(min_le_left ..).trans (min_le_right ..)⟩
  · intro s hs hz
    by_contra outside
    have far : s ∈ remote := ⟨hs,fun o => outside ⟨o.1.le,o.2.le⟩⟩
    have hlim := rem s far
    have small : |h s| ≤ α := abs_le.mpr hz
    have last : α ≤ δ/2 := min_le_right _ _
    linarith

theorem exists_edge_window (F : SplitEdge) {V : XYZ ≃ₜ XYZ} {r η : ℝ}
    (rp : 0 < r) (core : ∀ p, ‖p.2‖ ≤ r → (V p).1 = p.1+η*p.2.1)
    (negative : ∀ p ∈ F.early, p ≠ 0 → (V p).1 < 0)
    (positive : ∀ p ∈ F.late, p ≠ 0 → 0 < (V p).1)
    {W : Set ℝ} (wo : IsOpen W) (wa : F.active ∈ W)
    (mono : StrictMonoOn (fun s => (F.point s).1+η*(F.point s).2.1) W) :
    ∃ α > (0:ℝ), Nonempty (EdgeWindow F V r α) := by
  obtain ⟨a,ap,w,_⟩ := exists_edge_window_inside F rp core negative positive wo wa mono
  exact ⟨a,ap,⟨w⟩⟩

theorem common_edge_slab (F G : SplitEdge)
    (start : F.point F.start = G.point G.start) (finish : F.point F.finish = G.point G.finish)
    (meet : ∀ s ∈ Ioo F.start F.finish, ∀ t ∈ Ioo G.start G.finish,
      F.point s = G.point t → s = F.active ∧ t = G.active)
    (far : (F.point F.start).2 ≠ 0)
    (low : ∀ p ∈ F.early ∪ G.early, p.1 ≤ 0)
    (high : ∀ p ∈ F.late ∪ G.late, 0 ≤ p.1)
    (η : ℝ)
    (monoF : ∃ W : Set ℝ, IsOpen W ∧ F.active ∈ W ∧
      StrictMonoOn (fun s => (F.point s).1+η*(F.point s).2.1) W)
    (monoG : ∃ W : Set ℝ, IsOpen W ∧ G.active ∈ W ∧
      StrictMonoOn (fun s => (G.point s).1+η*(G.point s).2.1) W) :
    ∃ r > (0:ℝ), ∃ V : XYZ ≃ₜ XYZ, ∃ α > (0:ℝ),
      (∀ p, (V p).2 = p.2) ∧ (∀ p, ‖p.2‖ ≤ r → (V p).1 = p.1+η*p.2.1) ∧
      Nonempty (EdgeWindow F V r α) ∧ Nonempty (EdgeWindow G V r α) := by
  obtain ⟨r,rp,V,xy,core,lo,hi⟩ := separated_split_edges F G start finish meet far low high η monoF monoG
  obtain ⟨WF,of',af,mf⟩ := monoF
  obtain ⟨WG,og,ag,mg⟩ := monoG
  obtain ⟨a,ap,⟨w⟩⟩ := exists_edge_window F rp core (fun p hp => lo p (Or.inl hp))
    (fun p hp => hi p (Or.inl hp)) of' af mf
  obtain ⟨b,bp,⟨v⟩⟩ := exists_edge_window G rp core (fun p hp => lo p (Or.inr hp))
    (fun p hp => hi p (Or.inr hp)) og ag mg
  exact ⟨r,rp,V,min a b,lt_min ap bp,xy,core,w.shrink (min_le_left ..),v.shrink (min_le_right ..)⟩

end
end TrexagonTransfer.MarkedBandBall.DirectPin
