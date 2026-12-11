import IntrinsicEndpoint

namespace KnotRemanence.Oriented.DoublePointAudit
open Set
noncomputable section

/-- A label denotes a genuine spatial double point, with exactly its two
listed preimages in one turn of the source. Distinct labels cannot name the
same point. The conditions are exactly the double-point data in the
manuscript theorem's finite-type test. -/
theorem spatial_fibres {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (inPeriod : ∀ a, q a ∈ Ico 0 1) (distinct : Function.Injective q)
    (paired : ∀ i, K (q (i,false)) = K (q (i,true)))
    (complete : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≠ t → K s = K t →
      ∃ i e, s=q (i,e) ∧ t=q (i,!e)) :
    Function.Injective (fun i => K (q (i,false))) ∧
    ∀ i t, t ∈ Ico (0:ℝ) 1 →
      (K t = K (q (i,false)) ↔ t=q (i,false) ∨ t=q (i,true)) := by
  have fibres (i : Fin m) (t : ℝ) (h : t ∈ Ico (0:ℝ) 1) :
      K t = K (q (i,false)) ↔ t=q (i,false) ∨ t=q (i,true) := by
    constructor
    · intro eq
      by_cases first : q (i,false)=t
      · exact Or.inl first.symm
      · obtain ⟨j,e,h₁,h₂⟩ := complete _ (inPeriod _) _ h first eq.symm
        have p := distinct h₁
        have ij : i=j := congrArg Prod.fst p
        have side := congrArg Prod.snd p
        cases e
        · exact Or.inr (by simpa only [Bool.not_false,ij] using h₂)
        · cases side
    · rintro (rfl|rfl)
      · rfl
      · exact (paired i).symm
  refine ⟨?_,fibres⟩
  intro i j same
  rcases (fibres j (q (i,false)) (inPeriod _)).mp same with a|b
  · exact congrArg Prod.fst (distinct a)
  · exact congrArg Prod.fst (distinct b)
#print axioms spatial_fibres
end
end KnotRemanence.Oriented.DoublePointAudit
