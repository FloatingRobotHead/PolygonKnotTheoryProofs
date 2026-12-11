import OrientedCut
namespace KnotRemanence.Oriented.Progress
open Set Topology OnePoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev indexValue {I E : Type*} [Fintype I] (P : CyclicPolygon I E) (a i : I) :
    AddCircle (Fintype.card I : ℝ) := ((((P.orbitEnumeration a).symm i).val : ℝ) : AddCircle _)

private theorem index_next {I E : Type*} [Fintype I] (P : CyclicPolygon I E) (a i : I) :
    indexValue P a (P.next i) = indexValue P a i + (↑(1:ℝ) : AddCircle _) := by
  let k := ((P.orbitEnumeration a).symm i).val
  have hk : k < Fintype.card I := ((P.orbitEnumeration a).symm i).isLt
  unfold indexValue
  rw [P.orbitEnumeration_next, ← AddCircle.coe_add]
  by_cases h : k.succ < Fintype.card I
  · change (↑((k.succ % Fintype.card I : ℕ) : ℝ) : AddCircle (Fintype.card I : ℝ)) = ↑((k : ℝ)+1 : ℝ)
    rw [Nat.mod_eq_of_lt h,Nat.cast_succ]
  · have he : k.succ = Fintype.card I := by omega
    change (↑((k.succ % Fintype.card I : ℕ) : ℝ) : AddCircle (Fintype.card I : ℝ)) = ↑((k : ℝ)+1 : ℝ)
    rw [he,Nat.mod_self,Nat.cast_zero,← Nat.cast_succ,he]
    simpa using (AddCircle.coe_add_period (Fintype.card I : ℝ) 0).symm

private theorem index_self {I E : Type*} [Fintype I] (P : CyclicPolygon I E) (a : I) :
    ((P.orbitEnumeration a).symm a).val = 0 := by
  let z : Fin (Fintype.card I) := ⟨0, by have := P.at_least_three; omega⟩
  have h : (P.orbitEnumeration a).symm a = z := by
    apply (P.orbitEnumeration a).injective
    rw [Equiv.apply_symm_apply,P.orbitEnumeration_apply]
    simp [z]
  exact congrArg Fin.val h

private theorem index_add {I E : Type*} [Fintype I] (P : CyclicPolygon I E) (a b i : I) :
    indexValue P b i = indexValue P a i + indexValue P b a := by
  obtain ⟨k, rfl⟩ := P.connected a i
  induction k with
  | zero => simp [indexValue,index_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply',index_next,index_next,ih]
    abel

/-- Changing the first vertex is a positive shift on the parameter circle. -/
theorem periodic_rebase {I E : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : CyclicPolygon I E) (a b : I) :
    ∃ δ : ℝ, ∀ t, P.periodicParam a t = P.periodicParam b (δ+t) := by
  let L : ℝ := Fintype.card I
  let offset : ℝ := ((P.orbitEnumeration b).symm a).val
  have hl : L ≠ 0 := P.card_pos_real.ne'
  have addClock (y : CyclicEdgeDomain P.next) :
      P.clockHomeomorph b y = P.clockHomeomorph a y + (offset : AddCircle L) := by
    refine Quotient.inductionOn y ?_
    rintro ⟨i,s⟩
    change (((((P.orbitEnumeration b).symm i).val:ℝ) + (s:ℝ) :ℝ) : AddCircle L) =
      (((((P.orbitEnumeration a).symm i).val:ℝ) + (s:ℝ) :ℝ) : AddCircle L) + _
    rw [AddCircle.coe_add,AddCircle.coe_add]
    change indexValue P b i + _ = (indexValue P a i + _) + indexValue P b a
    rw [index_add P a b i]
    abel
  refine ⟨offset/L,fun t => ?_⟩
  unfold CyclicPolygon.periodicParam
  congr 1
  apply (P.clockHomeomorph b).injective
  rw [Homeomorph.apply_symm_apply]
  rw [addClock,Homeomorph.apply_symm_apply]
  change (↑(L*t) : AddCircle L) + ↑offset = ↑(L*(offset/L+t))
  rw [← AddCircle.coe_add]
  congr 1
  field_simp
  ring

theorem ClosesTo.of_shift {f : ℝ → PullSpace} {K J : Curve} {s : ℝ}
    (h : ClosesTo f K) (eq : ∀ t : ℝ, K t = J ((s+t : ℝ) : AddCircle (1:ℝ))) :
    ClosesTo f J := by
  obtain ⟨c,R,hR,H,hc,h⟩ := h
  refine ⟨s+c,R,hR,H,?_,fun t => ?_⟩
  · rw [← eq c]; exact hc
  · rw [add_assoc,← eq]; exact h t

#print axioms periodic_rebase
end
end KnotRemanence.Oriented.Progress
