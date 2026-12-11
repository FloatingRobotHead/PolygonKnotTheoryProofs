import TrexagonCompat
import TrexagonPinnedSlab
import TrexagonSlabArcs

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Trefoil Trefoil.DirectSlab
noncomputable section

noncomputable def physicalSlabChart (frame : Space ≃ₜ XYZ) (V : XYZ ≃ₜ XYZ) : (ℝ × ℂ) ≃ₜ Space :=
  (((Homeomorph.refl ℝ).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans V.symm).trans frame.symm

noncomputable def physicalArc (F : SplitEdge) (frame : Space ≃ₜ XYZ) (s : ℝ) : Space :=
  frame.symm (F.point (F.start+s*(F.finish-F.start)))

noncomputable def EdgeWindow.monotoneWindow {F : SplitEdge} {V : XYZ ≃ₜ XYZ} {r α : ℝ}
    (w : EdgeWindow F V r α) (frame : Space ≃ₜ XYZ) :
    MonotoneWindow (physicalSlabChart frame V) (physicalArc F frame) (-α) α := by
  let span := F.finish-F.start
  let time (s : ℝ) := F.start+s*span
  let unit (s : ℝ) := (s-F.start)/span
  have positive : 0 < span := sub_pos.mpr (F.before.trans F.after)
  have undo (s) : time (unit s) = s := by
    dsimp [time,unit]
    rw [div_mul_cancel₀ _ positive.ne']
    ring
  have m : StrictMono time := by
    intro a b ab
    change F.start+a*span < F.start+b*span
    linarith [mul_lt_mul_of_pos_right ab positive]
  have mu : StrictMono unit := by
    intro a b ab
    exact div_lt_div_of_pos_right (sub_lt_sub_right ab _) positive
  have t0 : time 0 = F.start := by simp [time]
  have t1 : time 1 = F.finish := by simp [time,span]
  have full {s : ℝ} : s ∈ Icc 0 1 ↔ time s ∈ Icc F.start F.finish := by
    rw [←t0,←t1]
    exact ⟨fun hs => ⟨m.monotone hs.1,m.monotone hs.2⟩,
      fun hs => ⟨m.le_iff_le.mp hs.1,m.le_iff_le.mp hs.2⟩⟩
  have ins {s : ℝ} : s ∈ Icc (unit w.lo) (unit w.hi) ↔ time s ∈ Icc w.lo w.hi := by
    change (_ ≤ s ∧ s ≤ _) ↔ (w.lo ≤ time s ∧ time s ≤ w.hi)
    rw [←m.le_iff_le (a := unit w.lo),←m.le_iff_le (b := unit w.hi),undo,undo]
  have heightAt (s : ℝ) : height (physicalSlabChart frame V) (physicalArc F frame s) =
      (V (F.point (time s))).1 := by
    change (V (frame (frame.symm _))).1 = _
    rw [frame.apply_symm_apply]
  refine { lo := unit w.lo, hi := unit w.hi,
           interval := mu.monotone (w.before.le.trans w.after.le),
           within := fun _ hs => full.mpr (w.within (ins.mp hs)),
           increasing := ?_, covers := ?_, localizes := ?_ }
  · intro a ha b hb ab
    dsimp only
    rw [heightAt,heightAt]
    exact w.increasing (ins.mp ha) (ins.mp hb) (m ab)
  · simpa only [heightAt,undo] using! w.covers
  · intro s hs hh
    rw [heightAt] at hh
    exact ins.mpr (w.localizes _ (full.mp hs) hh)

end
end TrexagonTransfer.MarkedBandBall.DirectPin
