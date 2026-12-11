import TrexagonCompat
import NondevelopablePath
import PhysicalEventApproximation
import SplitBandTwist

namespace Trefoil.Nondevelopable
open Set OneHole OneHole.Extraction SplitBand

theorem no_loss_of_arbitrarily_close_equal_shortcuts (K : AnalyticKnot) {a t : ℝ}
    (pairs : ∀ η : ℝ, 0 < η → ∃ l r : ℝ, t-η<l ∧ l<t ∧ t<r ∧ r<t+η ∧
      (IsUnknot (shortcut K a l) ↔ IsUnknot (shortcut K a r))) :
    ∀ (i ε : ℝ) (E : Event K), ¬LocalizedLoss K a t i ε E := by
  intro i ε E loss
  have lt := loss.bracket.2.1
  have tr := loss.bracket.2.2.1
  obtain ⟨l,r,lo,lt',tr',hi,same⟩ := pairs (min (t-E.L) (E.R-t))
    (lt_min (sub_pos.mpr lt) (sub_pos.mpr tr))
  have left := min_le_left (t-E.L) (E.R-t)
  have right := min_le_right (t-E.L) (E.R-t)
  exact (loss.after r ⟨tr',by linarith⟩).2 (same.mp (loss.before l ⟨by linarith,lt'⟩).2)

structure SwitchCollar (S T : Set Space) where
  inner : ℝ
  outer : ℝ
  width : ℝ
  outside : Set Space
  inner_lt : inner < outer
  width_bound : width^2 ≤ inner
  exterior : ∀ x ∈ outside, radialLevel x ≤ inner ∨ outer ≤ radialLevel x
  minus : AmbientIsotopic S (outside ∪ halfTwistRails inner outer width false)
  plus : AmbientIsotopic T (outside ∪ halfTwistRails inner outer width true)

theorem SwitchCollar.isotopy {S T : Set Space} (X : SwitchCollar S T) : AmbientIsotopic S T :=
  (X.minus.trans (crossing_switch_on_split_band_collar X.inner_lt X.width_bound X.outside X.exterior)).trans X.plus.symm

theorem equal_shortcuts_of_collar_path (K : AnalyticKnot) {a l r : ℝ} {n : ℕ}
    (c : Fin n → Bool) (resolution : (Fin n → Bool) → Set Space)
    (first : AmbientIsotopic (shortcut K a l) (resolution (fun _ => true)))
    (last : AmbientIsotopic (shortcut K a r) (resolution (fun _ => false)))
    (collar : ∀ i, Nonempty (SwitchCollar (resolution (before c (c i) i))
      (resolution (after c (c i) i)))) :
    IsUnknot (shortcut K a l) ↔ IsUnknot (shortcut K a r) := by
  have edge (i : Fin n) := (collar i).some.isotopy
  have iso_iff {S T : Set Space} (h : AmbientIsotopic S T) : IsUnknot S ↔ IsUnknot T :=
    ⟨fun u => h.symm.trans u,fun u => h.trans u⟩
  exact (iso_iff first).trans ((same_status_of_path_flips c (fun u => IsUnknot (resolution u))
    (fun i => iso_iff (edge i))).trans (iso_iff last).symm)

theorem excludes_loss_of_collar_paths (K : AnalyticKnot) (a t i : ℝ)
    (charts : ∀ η : ℝ, 0 < η → ∃ l r : ℝ, t-η<l ∧ l<t ∧ t<r ∧ r<t+η ∧
      ∃ (n : ℕ) (c : Fin n → Bool) (resolution : (Fin n → Bool) → Set Space),
        AmbientIsotopic (shortcut K a l) (resolution (fun _ => true)) ∧
        AmbientIsotopic (shortcut K a r) (resolution (fun _ => false)) ∧
        ∀ j, Nonempty (SwitchCollar (resolution (before c (c j) j))
          (resolution (after c (c j) j)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Event K, ¬LocalizedLoss K a t i δ E := by
  refine ⟨1,one_pos,no_loss_of_arbitrarily_close_equal_shortcuts K ?_ i 1⟩
  intro η hp
  obtain ⟨l,r,lo,lt',tr,hi,n,c,res,first,last,collars⟩ := charts η hp
  exact ⟨l,r,lo,lt',tr,hi,equal_shortcuts_of_collar_path K c res first last collars⟩

end Trefoil.Nondevelopable

namespace Trefoil.Nondevelopable
open Set OneHole OneHole.Extraction

theorem equal_shortcuts_of_status_path (K : AnalyticKnot) {a l r : ℝ} {n : ℕ}
    (c : Fin n → Bool) (resolution : (Fin n → Bool) → Set Space)
    (first : AmbientIsotopic (shortcut K a l) (resolution (fun _ => true)))
    (last : AmbientIsotopic (shortcut K a r) (resolution (fun _ => false)))
    (switch : ∀ i, IsUnknot (resolution (before c (c i) i)) ↔
      IsUnknot (resolution (after c (c i) i))) :
    IsUnknot (shortcut K a l) ↔ IsUnknot (shortcut K a r) := by
  have iso_iff {S T : Set Space} (h : AmbientIsotopic S T) :
      IsUnknot S ↔ IsUnknot T :=
    ⟨fun u => h.symm.trans u,fun u => h.trans u⟩
  exact (iso_iff first).trans ((same_status_of_path_flips c
    (fun u => IsUnknot (resolution u)) switch).trans (iso_iff last).symm)

theorem excludes_loss_of_status_paths (K : AnalyticKnot) (a t i : ℝ)
    (comparisons : ∀ η : ℝ, 0 < η → ∃ l r : ℝ,
      t-η < l ∧ l < t ∧ t < r ∧ r < t+η ∧
      ∃ (n : ℕ) (c : Fin n → Bool) (resolution : (Fin n → Bool) → Set Space),
        AmbientIsotopic (shortcut K a l) (resolution (fun _ => true)) ∧
        AmbientIsotopic (shortcut K a r) (resolution (fun _ => false)) ∧
        ∀ j, IsUnknot (resolution (before c (c j) j)) ↔
          IsUnknot (resolution (after c (c j) j))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Event K, ¬LocalizedLoss K a t i δ E := by
  refine ⟨1,one_pos,no_loss_of_arbitrarily_close_equal_shortcuts K ?_ i 1⟩
  intro η hp
  obtain ⟨l,r,lo,lt',tr,hi,n,c,res,first,last,switch⟩ := comparisons η hp
  exact ⟨l,r,lo,lt',tr,hi,equal_shortcuts_of_status_path K c res first last switch⟩

end Trefoil.Nondevelopable
