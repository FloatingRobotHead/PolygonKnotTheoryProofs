import TrexagonCompat
import Trefoil.Ambient
import Mathlib.Topology.Order.IntermediateValue

namespace Trefoil.Slide
open Set

noncomputable def bend (l r c d x : ℝ) : ℝ :=
  x + (d-c)*max 0 (min ((x-l)/(c-l)) ((r-x)/(r-c)))

theorem continuous_bend {B : Type*} [TopologicalSpace B] (l r : ℝ) {c d x : B → ℝ}
    (hc : Continuous c) (hd : Continuous d) (hx : Continuous x)
    (good : ∀ b, c b ∈ Ioo l r) :
    Continuous (fun b => bend l r (c b) (d b) (x b)) := by
  unfold bend
  fun_prop (disch := first | exact fun b => (sub_pos.mpr (good b).1).ne' | exact fun b => (sub_pos.mpr (good b).2).ne')

@[simp] theorem bend_self (l r c x : ℝ) : bend l r c c x=x := by simp [bend]

theorem outside {l r c : ℝ} (hc : c∈Ioo l r) (d x : ℝ) (h : x≤l ∨ r≤x) :
    bend l r c d x=x := by
  have e : min ((x-l)/(c-l)) ((r-x)/(r-c))≤0 := by
    rcases h with lo|hi
    · exact (min_le_left ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo) (sub_nonneg.mpr hc.1.le))
    · exact (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sub_nonneg.mpr hc.2.le))
  simp [bend,max_eq_left e]

private theorem left {l r c : ℝ} (hc : c∈Ioo l r) (d : ℝ) {x : ℝ} (h : x∈Icc l c) :
    bend l r c d x=l+(x-l)/(c-l)*(d-l) := by
  have A := div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hc.1.le)
  have B : (x-l)/(c-l)≤1 := (div_le_one (sub_pos.mpr hc.1)).mpr (by linarith [h.2])
  have C : 1≤(r-x)/(r-c) := (one_le_div (sub_pos.mpr hc.2)).mpr (by linarith [h.2])
  rw [bend,min_eq_left (B.trans C),max_eq_right A]
  field_simp [(sub_pos.mpr hc.1).ne'] <;> ring

private theorem right {l r c : ℝ} (hc : c∈Ioo l r) (d : ℝ) {x : ℝ} (h : x∈Icc c r) :
    bend l r c d x=r-(r-x)/(r-c)*(r-d) := by
  have A := div_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hc.2.le)
  have B : (r-x)/(r-c)≤1 := (div_le_one (sub_pos.mpr hc.2)).mpr (by linarith [h.1])
  have C : 1≤(x-l)/(c-l) := (one_le_div (sub_pos.mpr hc.1)).mpr (by linarith [h.1])
  rw [bend,min_eq_right (B.trans C),max_eq_right A]
  field_simp [(sub_pos.mpr hc.2).ne'] <;> ring

theorem mark {l r c : ℝ} (hc : c∈Ioo l r) (d : ℝ) : bend l r c d c=d := by
  rw [left hc d ⟨hc.1.le,le_rfl⟩,div_self (sub_pos.mpr hc.1).ne'];ring

theorem undo {l r c d : ℝ} (hc : c∈Ioo l r) (hd : d∈Ioo l r) (x : ℝ) :
    bend l r d c (bend l r c d x)=x := by
  by_cases o : x≤l ∨ r≤x
  · rw [outside hc _ _ o,outside hd _ _ o]
  push_neg at o
  rcases le_total x c with h|h
  · let q := (x-l)/(c-l)
    have q0 : 0≤q := div_nonneg (by linarith [o.1]) (by linarith [hc.1])
    have q1 : q≤1 := (div_le_one (sub_pos.mpr hc.1)).mpr (by linarith)
    have dst : l+q*(d-l)∈Icc l d := ⟨by nlinarith [mul_nonneg q0 (sub_nonneg.mpr hd.1.le)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr hd.1.le)]⟩
    rw [left hc d ⟨o.1.le,h⟩,left hd c dst]
    dsimp [q];field_simp [(sub_pos.mpr hc.1).ne',(sub_pos.mpr hd.1).ne'] <;> ring
  · let q := (r-x)/(r-c)
    have q0 : 0≤q := div_nonneg (by linarith [o.2]) (by linarith [hc.2])
    have q1 : q≤1 := (div_le_one (sub_pos.mpr hc.2)).mpr (by linarith)
    have dst : r-q*(r-d)∈Icc d r := ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr hd.2.le)],
      by nlinarith [mul_nonneg q0 (sub_nonneg.mpr hd.2.le)]⟩
    rw [right hc d ⟨h,o.2.le⟩,right hd c dst]
    dsimp [q];field_simp [(sub_pos.mpr hc.2).ne',(sub_pos.mpr hd.2).ne'] <;> ring

theorem inside {l r c d x : ℝ} (hc : c∈Ioo l r) (hd : d∈Ioo l r) (hx : x∈Ioo l r) :
    bend l r c d x ∈ Ioo l r := by
  by_contra n
  have o : bend l r c d x≤l ∨ r≤bend l r c d x := by
    by_cases h : l<bend l r c d x
    · exact Or.inr (le_of_not_gt (fun v => n ⟨h,v⟩))
    · exact Or.inl (le_of_not_gt h)
  have eq := (outside hd c _ o).symm.trans (undo hc hd x)
  rw [eq] at o
  exact o.elim (not_le.mpr hx.1) (not_le.mpr hx.2)

theorem strict {l r c d : ℝ} (hc : c∈Ioo l r) (hd : d∈Ioo l r) :
    StrictMono (bend l r c d) := by
  have inj : Function.Injective (bend l r c d) := Function.LeftInverse.injective (undo hc hd)
  have cont : Continuous (bend l r c d) := continuous_bend l r continuous_const continuous_const continuous_id (fun _ => hc)
  rcases cont.strictMono_of_inj inj with h|h
  · exact h
  · have z := h (hc.1.trans hc.2)
    rw [outside hc _ _ (Or.inl le_rfl),outside hc _ _ (Or.inr le_rfl)] at z
    linarith [hc.1,hc.2]

end Trefoil.Slide
