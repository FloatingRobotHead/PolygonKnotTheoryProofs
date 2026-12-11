module

public import KnotRemanence.RegularSliceLongCut

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I E : Type*} [Fintype I]

theorem CyclicPolygon.orbitEnumeration_of_rotation (P : CyclicPolygon I E)
    (e : Fin (Fintype.card I) ≃ I)
    (he : ∀ i, e (finRotate _ i) = P.next (e i)) :
    P.orbitEnumeration (e ⟨0,by have := P.at_least_three; omega⟩) = e := by
  letI : NeZero (Fintype.card I) := ⟨by have := P.at_least_three; omega⟩
  have h : Function.Semiconj e (finRotate _) P.next := he
  apply Equiv.ext
  intro i
  have hh := h.iterate_right i.val 0
  rw [← finCycle_eq_finRotate_iterate (k := i),finCycle_apply,zero_add] at hh
  rw [P.orbitEnumeration_apply,Equiv.Perm.coe_pow]
  exact hh.symm

variable [TopologicalSpace I] [DiscreteTopology I] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem CyclicPolygon.edgeTime_lt_iff (P : CyclicPolygon I E) (a i k : I)
    {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    P.edgeTime a i s < P.edgeTime a k t ↔
      (P.orbitEnumeration a).symm i < (P.orbitEnumeration a).symm k ∨ (i = k ∧ s < t) := by
  rw [edgeTime,edgeTime,div_lt_div_iff_of_pos_right P.card_pos_real]
  by_cases hik : i = k
  · subst k
    simp
  · have hn : ((P.orbitEnumeration a).symm i).val ≠ ((P.orbitEnumeration a).symm k).val :=
      fun h => hik ((P.orbitEnumeration a).symm.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hn with h | h
    · have hgap : (((P.orbitEnumeration a).symm i).val : ℝ)+1 ≤
          ((P.orbitEnumeration a).symm k).val := by exact_mod_cast h
      exact iff_of_true (by linarith [hs.2,ht.1]) (Or.inl h)
    · have hgap : (((P.orbitEnumeration a).symm k).val : ℝ)+1 ≤
          ((P.orbitEnumeration a).symm i).val := by exact_mod_cast h
      exact iff_of_false (by linarith [hs.1,ht.2])
        (fun h' => h'.elim (not_lt_of_gt h) (fun h' => hik h'.1))

variable {n r : ℕ}

/-- Enumeration by increasing retained index has the same starting point
and successor as the polygon clock used by the long cut. -/
theorem IndependentDeletion.retained_clock_order
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : Fin n → Point3) (x : Cube r) :
    let P := (numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x
    ∃ a : D.Retained x, ∀ i k : D.Retained x,
      (P.orbitEnumeration a).symm i < (P.orbitEnumeration a).symm k ↔ i.val < k.val := by
  let P := (numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x
  let e : Fin (Fintype.card (D.Retained x)) ≃ D.Retained x :=
    (finCongr (D.retained_card x)).trans (D.retainedIndexOrder x)
  have hrotcast (i : Fin (Fintype.card (D.Retained x))) :
      finCongr (D.retained_card x) (finRotate _ i) =
        finRotate _ (finCongr (D.retained_card x) i) := by
    have castrot {m k : ℕ} (h : m = k) (i : Fin m) :
        finCongr h (finRotate m i) = finRotate k (finCongr h i) := by
      subst k
      rfl
    exact castrot _ i
  have he (i : Fin (Fintype.card (D.Retained x))) : e (finRotate _ i) = P.next (e i) := by
    change D.retainedIndexOrder x (finCongr (D.retained_card x) (finRotate _ i)) = _
    rw [hrotcast,D.retainedIndexOrder_next hn hrot]
    rfl
  let z : Fin (Fintype.card (D.Retained x)) := ⟨0,by have := P.at_least_three; omega⟩
  have h := P.orbitEnumeration_of_rotation e he
  refine ⟨e z,fun i k => ?_⟩
  rw [h]
  have hm : StrictMono (fun l => (e l).val) :=
    (D.retainedIndexOrder_strictMono x).comp (fun _ _ h => h)
  simpa only [Equiv.apply_symm_apply] using (hm.lt_iff_lt (a := e.symm i) (b := e.symm k)).symm

end
end KnotRemanence
