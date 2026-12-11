import TameOrderBridge

namespace KnotRemanence.Oriented.ClassicalTame
open Set Topology
noncomputable section

/-- Finite-type knot remanence for invariants defined directly on oriented
tame knot types. Every value in the hypotheses and conclusion is taken on
that quotient. Every step inserts one new point of the original curve. -/
theorem finite_type_knot_remanence_on_tame_types
    {G : Type*} [AddCommGroup G] {d : ℕ} (degree : 1 ≤ d)
    (g : TameKnotType → G) (finiteType : TameImmersionOrder d g)
    (γ : ℝ → Point3) (periodic : Function.Periodic γ 1)
    (embedded : InjOn γ (Ico 0 1))
    (analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (regular : ∀ t, sourceVelocity γ t ≠ 0)
    (detects : g (typeOf (closedSource 1 0 γ) (analytic_curve_tame periodic embedded analytic regular)) ≠
      g (typeOf unknot unknot_tame)) :
    ∃ (n : ℕ) (_hn : 3 ≤ n), n ≤ 4*d ∧ ∃ u : (k : ℕ) → Fin (n+k) → ℝ,
      ∃ tame : ∀ k, IsTame (polygon (by omega) (γ ∘ u k)),
      (∀ k, StrictMono (u k) ∧ ∀ i, u k i ∈ Ioo 0 1) ∧
      (∀ k, Function.Injective (γ ∘ u k)) ∧
      (∀ k, ∃ p, p ∉ range (γ ∘ u k) ∧
        range (γ ∘ u (k+1)) = insert p (range (γ ∘ u k))) ∧
      (∀ k, IsEmbedding (polygon (by omega) (γ ∘ u k))) ∧
      (∀ k, typeOf (polygon (by omega) (γ ∘ u k)) (tame k) =
        typeOf (polygon (by omega) (γ ∘ u 0)) (tame 0)) ∧
      (∀ k, g (typeOf (polygon (by omega) (γ ∘ u k)) (tame k)) ≠ g (typeOf unknot unknot_tame) ∧
        ¬ SameOrientedType (polygon (by omega) (γ ∘ u k)) unknot) ∧
      (∀ N : ℕ, n ≤ N → ∃ k, n+k=N) := by
  let base := analytic_curve_tame periodic embedded analytic regular
  have detect : value g (closedSource 1 0 γ) ≠ value g unknot := by
    rwa [value_on_tame _ _ base,value_on_tame _ _ unknot_tame]
  obtain ⟨n,hn,bound,u,ord,ins,emb,same,nontriv,sizes⟩ :=
    SpatialOrderAudit.manuscript_from_immersions degree (value g) (value_invariant g)
      (positive_from_tame finiteType) γ periodic embedded analytic regular detect
  let tame (k : ℕ) := polygon_tame (by omega : 3 ≤ n+k) (γ ∘ u k) (emb k)
  refine ⟨n,hn,bound,u,tame,ord,?_,ins,emb,?_,?_,sizes⟩
  · intro k i j eq
    exact (ord k).1.injective (embedded ⟨((ord k).2 i).1.le,((ord k).2 i).2⟩
      ⟨((ord k).2 j).1.le,((ord k).2 j).2⟩ eq)
  · intro k
    exact ((typeOf_eq_iff (tame 0) (tame k)).mpr (same k)).symm
  · intro k
    obtain ⟨nz,knotted⟩ := nontriv k
    rw [value_on_tame _ _ (tame k),value_on_tame _ _ unknot_tame] at nz
    exact ⟨nz,knotted⟩

#print axioms finite_type_knot_remanence_on_tame_types
end
end KnotRemanence.Oriented.ClassicalTame
