import SpatialOrderAudit
namespace KnotRemanence.Oriented.SpatialOrderAudit
open Set Filter Topology
open scoped ContDiff
noncomputable section

theorem bump_smooth (s δ : ℝ) : ContDiff ℝ ∞ (bump s δ) := by
  unfold bump gap
  fun_prop

/-- The perturbation is a constant translation on a neighborhood of the
designated branch. -/
theorem bump_one_near_visit (s : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ t in 𝓝 s, bump s δ t=1 := by
  have h : Continuous (fun t => 2*gap s t) := by unfold gap; fun_prop
  have lt : 2*gap s s<δ := by simpa [gap] using hd
  filter_upwards [h.continuousAt.eventually_lt_const lt] with t ht
  exact bump_inside hd ht.le

/-- The support can be confined to *any* prescribed open parameter arc,
including one that crosses the chosen seam of the circle. -/
theorem bump_localizes (s : ℝ) (hs : s∈Ico (0:ℝ) 1) (U : Set ℝ)
    (op : IsOpen U) (inside : s∈U) (seam : (0:ℝ)∈U ↔ 1∈U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t∈Icc (0:ℝ) 1, t∉U → bump s δ t=0 := by
  let A := Icc (0:ℝ) 1 ∩ Uᶜ
  have compact : IsCompact A := isCompact_Icc.inter_right op.isClosed_compl
  have away (t : ℝ) (h : t∈A) : 0<gap s t := by
    have ne : t ≠ s := fun eq => h.2 (eq ▸ inside)
    rcases lt_or_eq_of_le h.1.2 with lt|eq
    · exact gap_pos hs ⟨h.1.1,lt⟩ ne
    · subst t
      have neq : (0:ℝ)≠s := fun eq => h.2 (seam.mp (eq ▸ inside))
      have zp : 0<gap s 0 := gap_pos hs ⟨le_rfl,zero_lt_one⟩ neq
      rwa [show gap s 1=gap s 0 by
        unfold gap
        rw [show (1-s)*(2*Real.pi)=(0-s)*(2*Real.pi)+2*Real.pi by ring,Real.cos_add_two_pi]]
  by_cases nonempty : A.Nonempty
  · have cont : Continuous (gap s) := by unfold gap; fun_prop
    obtain ⟨t,ht,least⟩ := compact.exists_isMinOn nonempty cont.continuousOn
    have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
    filter_upwards [pos,eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (away t ht))] with δ hd hδ
    intro x hx out
    exact bump_outside hd (le_trans (le_of_lt hδ) (least ⟨hx,out⟩))
  · exact Eventually.of_forall (fun _ x hx out => False.elim (nonempty ⟨x,hx,out⟩))
#print axioms bump_localizes
end
end KnotRemanence.Oriented.SpatialOrderAudit
