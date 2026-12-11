module

public import KnotRemanence.OrderedMotionValues
public import KnotRemanence.InscribedApproximation

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- The minimality argument runs on generic polygons in the increasing
source chamber. Smaller deletion witnesses qualify in the same chamber. -/
theorem ordered_4d_compression {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (γ : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (a b : ℝ) (hi : InjOn γ (Ioo a b))
    (hr : ∀ x ∈ Ioo a b, sourceVelocity γ x ≠ 0)
    (v : Set Point3 → G) (hv : TraceIsotopyInvariant v) (weight : ArrowShape → G)
    (formula : BoundedPolygonGaussFormula d v weight)
    (zeroEnd : ∀ n, 5 ≤ n → ∃ (h₃ : 3 ≤ n) (u : Fin n → ℝ),
      u ∈ orderedParameterChamber n a b ∧ u ∉ coplanarityWalls γ n ∧
      v (numberedPolygon h₃ (fun i => γ (u i))).trace = 0)
    (witness : ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ),
      u ∈ orderedParameterChamber n a b ∧ u ∉ coplanarityWalls γ n ∧
      VertexGeneralPosition (fun i => γ (u i)) ∧
      v (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n a b ∧ u ∉ coplanarityWalls γ n ∧
      VertexGeneralPosition (fun i => γ (u i)) ∧
      v (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0 := by
  classical
  let n := Nat.find witness
  obtain ⟨hn,u,hu,hw,hgp,hvne⟩ := Nat.find_spec witness
  by_cases hbound : n ≤ 4*d
  · exact ⟨n,hn,u,hbound,hu,hw,hgp,hvne⟩
  have hlarge : 4*d < n := lt_of_not_ge hbound
  have hsmall : SmallerOrderedValuesZero γ a b v n := by
    intro m hm hmn w hw hW hgp
    by_contra hne
    exact Nat.find_min witness hmn ⟨hm,w,hw,hW,hgp,hne⟩
  obtain ⟨hm,w,hw',hW,hzero⟩ := zeroEnd n (by omega)
  obtain ⟨M⟩ := ordered_fixed_source_motion (n := n) (by omega)
    γ hγ hplane a b hi hr u w hu hw' hw hW
  exact (hvne ((M.ordered_value_eq hd hlarge γ hγ a b hi v hv weight formula hsmall).trans hzero)).elim

/-- The ambient approximation supplies the initial witness from the actual
source, while the bounded formula is kept outside the geometric proof. -/
theorem analytic_source_4d_of_gauss_formula {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (L : ℝ) [Fact (0 < L)] (γ vel : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (hper : Function.Periodic γ L)
    (hi : InjOn γ (Ico 0 L)) (hvel : ∀ t, HasDerivAt γ (vel t) t)
    (hc : Continuous vel) (hr : ∀ t, vel t ≠ 0)
    (v : Set Point3 → G) (hv : TraceIsotopyInvariant v)
    (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (zeroEnd : ∀ n, 5 ≤ n → ∃ (h₃ : 3 ≤ n) (u : Fin n → ℝ),
      u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
      v (numberedPolygon h₃ (fun i => γ (u i))).trace = 0)
    (hsource : v (γ '' Ico 0 L) ≠ 0) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
      VertexGeneralPosition (fun i => γ (u i)) ∧
      v (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0 := by
  have hvreg (t : ℝ) : sourceVelocity γ t = vel t := by
    funext i
    exact (((ContinuousLinearMap.proj i : Point3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hvel t))).deriv
  apply ordered_4d_compression hd γ hγ hplane 0 L (hi.mono Ioo_subset_Ico_self)
    (fun t _ ht => hr t ((hvreg t).symm ▸ ht)) v hv weight formula zeroEnd
  obtain ⟨n,hn,u,hu,hw,hA⟩ := exists_generic_inscribed_approximation L γ vel hγ hplane hper hi hvel hc hr
  refine ⟨n,by omega,u,hu,hw,vertexGeneralPosition_of_off_walls γ u hn hw,?_⟩
  have he := hv _ _ hA
  exact fun h => hsource (he.trans h)

end
end KnotRemanence
