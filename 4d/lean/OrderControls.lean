import IntrinsicEndpoint

namespace KnotRemanence.Oriented.SpatialOrderAudit.IndependentControls
open Set Filter Topology
noncomputable section

-- Every abelian group has examples satisfying the complete spatial order test.
theorem constant_finite_type {G : Type*} [AddCommGroup G] (g : G) (d : ℕ) :
    Invariant (fun _ => g) ∧ PositiveImmersionOrder d (fun _ => g) := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro K q N periodic smooth regular visits distinct paired only positive
  exact Filter.Eventually.of_forall (fun δ => Filter.Eventually.of_forall
    (fun ε _ => by change altSum d (fun _ => g) - altSum d (fun _ => g) = 0; exact sub_self _))

-- The cube test can return nonzero even for a two-crossing integer table.
theorem two_crossings : altSum 2 (fun b => if b 0 && b 1 then (1 : ℤ) else 0) = 1 := by decide

#print axioms constant_finite_type
#print axioms two_crossings
end
end KnotRemanence.Oriented.SpatialOrderAudit.IndependentControls
