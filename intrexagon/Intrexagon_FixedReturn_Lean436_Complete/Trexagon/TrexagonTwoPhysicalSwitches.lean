import TrexagonCompat
import TrexagonPhysicalPinnedCorner
import TrexagonDirectChamberSwitch

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter
open GraphMetric
open TrexagonTransfer.MarkedBandBall
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

theorem both_pinned_coefficient_switches (D : SourceBumps K a t 2) (at' : a<t)
    (order : D.site 0 < D.site 1) {ρ R u v : ℝ} (rp : 0 < ρ)
    (inside : ρ < R) (hu : |u|=ρ) (hv : |v|=ρ)
    (box : ∀ z : Fin 2 → ℝ, (∀ k, |z k| < R) →
      D.family.regularEdges (t,z) ∧ ((∀ k, z k ≠ 0) → D.family.onlyJoins (t,z)))
    (frame : Fin 2 → Space ≃ₜ XYZ) (H X : Fin 2 → Space →L[ℝ] ℝ)
    (h₀ x₀ : Fin 2 → ℝ)
    (hCoord : ∀ j p, (frame j p).1 = H j p + h₀ j)
    (xCoord : ∀ j p, (frame j p).2.1 = X j p + x₀ j)
    (chord : ∀ j s, frame j (edge (K.curve a) (K.curve t) s) =
      (0,(s-(D.chart j).fraction t,0)))
    (velocity : ∀ j, 0 < H j (deriv K.curve (D.site j)))
    (early : ∀ j s, s ∈ Icc a (D.site j) → H j (K.curve s)+h₀ j ≤ 0)
    (late : ∀ j s, s ∈ Icc (D.site j) t → 0 ≤ H j (K.curve s)+h₀ j)
    (label0 : u * H 1 (D.chart 0).normal ≤ 0)
    (label1 : v * H 0 (D.chart 1).normal ≤ 0) :
    AmbientIsotopic (D.family.trace (t,![-u,-v])) (D.family.trace (t,![u,-v])) ∧
    AmbientIsotopic (D.family.trace (t,![u,-v])) (D.family.trace (t,![u,v])) ∧
    AmbientIsotopic (D.family.trace (t,![-u,-v])) (D.family.trace (t,![u,v])) := by
  have Rpos := rp.trans inside
  have un : u ≠ 0 := by rintro rfl; simp at hu; linarith
  have vn : v ≠ 0 := by rintro rfl; simp at hv; linarith
  let b0 (_ : Fin 2) := -v
  let b1 (_ : Fin 2) := u
  have upd0 (d : ℝ) : Function.update b0 0 d = ![d,-v] := by
    funext k; fin_cases k <;> simp [b0]
  have upd1 (d : ℝ) : Function.update b1 1 d = ![u,d] := by
    funext k; fin_cases k <;> simp [b1]
  have old0 := (box (Function.update b0 0 0) (by
    intro k; fin_cases k <;> simp [b0,hv,inside,Rpos])).1
  have old1 := (box (Function.update b1 1 0) (by
    intro k; fin_cases k <;> simp [b1,hu,inside,Rpos])).1
  apply D.linked_chamber_switches rp inside hu hv box
  · have motion := D.pinned_coefficient_switch 0 b0 at' (fun _ _ => neg_ne_zero.mpr vn)
      old0 (frame 0) (H 0) (X 0) (h₀ 0) (x₀ 0) (hCoord 0) (xCoord 0)
      (chord 0) (velocity 0) (fun k ne => by
        fin_cases k
        · exact (ne rfl).elim
        · exact Or.inl ⟨order,by simpa [b0] using! neg_nonneg.mpr label1⟩)
      (early 0) (late 0)
    simpa only [upd0] using! motion
  · have motion := D.pinned_coefficient_switch 1 b1 at' (fun _ _ => un)
      old1 (frame 1) (H 1) (X 1) (h₀ 1) (x₀ 1) (hCoord 1) (xCoord 1)
      (chord 1) (velocity 1) (fun k ne => by
        fin_cases k
        · exact Or.inr ⟨order,label0⟩
        · exact (ne rfl).elim)
      (early 1) (late 1)
    simpa only [upd1] using! motion

end
end Trefoil.OneHole.Extraction.SourceBumps
