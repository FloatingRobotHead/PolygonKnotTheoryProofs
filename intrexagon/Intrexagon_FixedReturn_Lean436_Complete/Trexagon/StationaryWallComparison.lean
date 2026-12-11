import TrexagonCompat
import PhysicalEventApproximation

namespace Trefoil.OneHole.Extraction
open Set

namespace StationaryWall

theorem excludes_of_arbitrarily_close_comparisons
    {K : AnalyticKnot} {a t i : ℝ}
    (compare : ∀ η : ℝ, 0 < η → ∃ l ∈ Ioo (t-η) t, ∃ r ∈ Ioo t (t+η),
      IsUnknot (shortcut K a l) ↔ IsUnknot (shortcut K a r)) :
    ∀ ε : ℝ, ∀ E : Event K, ¬ LocalizedLoss K a t i ε E := by
  intro ε E loss
  let η := min (t-E.L) (E.R-t)
  obtain ⟨l, hl, r, hr, iff⟩ := compare η
    (lt_min (sub_pos.mpr loss.bracket.2.1) (sub_pos.mpr loss.bracket.2.2.1))
  have ll : E.L ≤ l := by linarith [hl.1, show η ≤ t-E.L from min_le_left ..]
  have rr : r ≤ E.R := by linarith [hr.2, show η ≤ E.R-t from min_le_right ..]
  exact (loss.after r ⟨hr.1,rr⟩).2 (iff.mp (loss.before l ⟨ll,hl.2⟩).2)

theorem route_to_accessible {n : ℕ} (status : (Fin n → Bool) → Prop)
    (start accessible : Fin n → Bool)
    (step : ∀ (i : Fin n) (u v : Fin n → Bool), u i ≠ v i →
      (∀ j, j ≠ i → u j = v j) →
      (∀ j, u j ≠ accessible j → j ≠ i → i.val < j.val) →
      (status u ↔ status v)) :
    status accessible ↔ status start := by
  let stage (k : Nat) (j : Fin n) := if k ≤ j.val then start j else accessible j
  have path (k : Nat) (hk : k ≤ n) : status (stage k) ↔ status (stage 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have kn : k<n := by omega
      let i : Fin n := ⟨k,kn⟩
      have off (j : Fin n) (ne : j ≠ i) : stage (k+1) j = stage k j := by
        have h : j.val ≠ k := fun eq => ne (Fin.ext eq)
        simp only [stage, show (k+1 ≤ j.val) ↔ (k ≤ j.val) by omega]
      have one : status (stage (k+1)) ↔ status (stage k) := by
        by_cases e : stage (k+1) i = stage k i
        · have same : stage (k+1) = stage k := by
            funext j
            by_cases eq : j=i
            · exact eq ▸ e
            · exact off j eq
          rw [same]
        · apply step i _ _ e off
          intro j diff _
          change k < j.val
          by_contra! bad
          exact diff (if_neg (show ¬ k+1 ≤ j.val by omega))
      exact one.trans (ih (by omega))
  have last : stage n = accessible := by
    funext j; simp [stage,Nat.not_le_of_lt j.isLt]
  have first : stage 0 = start := by funext j; simp [stage]
  simpa only [last, first] using! path n (le_refl n)

theorem endpoint_comparison {n : ℕ} {A B : Set Space} (resolve : (Fin n → Bool) → Set Space)
    (left right accessible : Fin n → Bool)
    (L : AmbientIsotopic A (resolve left)) (R : AmbientIsotopic B (resolve right))
    (flip : ∀ (i : Fin n) (u v : Fin n → Bool), u i ≠ v i →
      (∀ j, j ≠ i → u j = v j) →
      (∀ j, u j ≠ accessible j → j ≠ i → i.val < j.val) →
      (IsUnknot (resolve u) ↔ IsUnknot (resolve v))) :
    IsUnknot A ↔ IsUnknot B := by
  let status u := IsUnknot (resolve u)
  have lr := (route_to_accessible status left accessible flip).symm.trans
    (route_to_accessible status right accessible flip)
  exact ⟨fun h => R.trans (lr.mp (L.symm.trans h)),
    fun h => L.trans (lr.mpr (R.symm.trans h))⟩

end StationaryWall
end Trefoil.OneHole.Extraction
