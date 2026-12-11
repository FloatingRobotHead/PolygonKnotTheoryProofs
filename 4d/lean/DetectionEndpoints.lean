import OrientedRemanenceCore
namespace KnotRemanence.Oriented.EndpointAudit
open Set Topology
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The clock used by the long-cut geometry traverses a numbered polygon in increasing
vertex order when its base vertex is zero. -/
theorem numbered_clock_index {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3) (i : Fin n) :
    (((numberedPolygon hn p).orbitEnumeration ⟨0, by omega⟩).symm i).val = i.val := by
  let : NeZero n := ⟨by omega⟩
  let P := numberedPolygon hn p
  let a : Fin n := 0
  let k := (P.orbitEnumeration a).symm i
  let j : Fin n := ⟨k.val, by simpa using k.isLt⟩
  have atIndex := (P.orbitEnumeration a).apply_symm_apply i
  change P.orbitEnumeration a k = i at atIndex
  rw [P.orbitEnumeration_apply] at atIndex
  change ((finRotate n) ^ j.val) (0 : Fin n) = i at atIndex
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate (k := j),
    finCycle_apply, zero_add] at atIndex
  exact congrArg Fin.val atIndex

/-- The grid parametrization in the manuscript theorem agrees around the entire
circle with the positive traversal used in the polygon geometry. -/
theorem polygon_eq_periodic {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3) :
    polygon hn p = closedSource 1 0 ((numberedPolygon hn p).periodicParam ⟨0, by omega⟩) := by
  let P := numberedPolygon hn p
  let a : Fin n := ⟨0, by omega⟩
  let : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  funext x
  let t := (AddCircle.equivIco (1 : ℝ) 0 x).val
  have ht : t ∈ Ico 0 1 := by simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 x).property
  have coe : (t : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIco
  obtain ⟨i,s,hs,eqt⟩ := P.exists_edgeTime a ht
  have time : t = ((i.val : ℝ) + (s : ℝ)) / n := by
    rw [eqt, CyclicPolygon.edgeTime, numbered_clock_index hn p]
    simp
  have cell : t ∈ Icc ((i.val : ℝ)*(1/(n : ℝ))) (((i.val+1:ℕ):ℝ)*(1/(n : ℝ))) := by
    rw [time]
    push_cast
    constructor <;> field_simp <;> linarith [s.property.1,s.property.2]
  rw [← coe]
  unfold polygon closedSource
  rw [AddCircle.liftIco_zero_coe_apply ht, AddCircle.liftIco_zero_coe_apply ht,
    gridPolyline_on_cell _ (one_div_pos.mpr hn0) i.val cell, cyclicSamples_value, cyclicSamples_next]
  change _ = P.periodicParam a t
  rw [eqt, P.periodicParam_edge]
  change AffineMap.lineMap (p i) (p (finRotate n i))
    ((P.edgeTime a i s - (i.val : ℝ)*(1/(n : ℝ)))/(1/(n : ℝ))) = _
  rw [← eqt,time]
  congr 1
  field_simp
  ring

theorem polygon_embedding {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3)
    (h : (numberedPolygon hn p).HasSimpleEdges) : IsEmbedding (polygon hn p) := by
  let P := numberedPolygon hn p
  let a : Fin n := ⟨0, by omega⟩
  rw [polygon_eq_periodic hn p]
  apply (closedSource_isClosedEmbedding 1 0 _ (P.periodicParam_continuous a).continuousOn
    _ _).isEmbedding
  · simpa using (P.periodicParam_periodic a 0).symm
  · simpa using P.periodicParam_injOn a h

/-- Detection at every exact count required in the manuscript, with no
extra geometry assumed and no new use of the finite-type formula. -/
theorem exact_count_of_detection {G : Type*} (d : ℕ) (v : Curve → G) (hv : Invariant v)
    (γ : ℝ → Point3) (h : DetectionWithPadding d v γ) (N : ℕ) (hN : 4*d ≤ N) :
    ∃ (hn : 3 ≤ N) (w : Fin N → ℝ),
      w ∈ orderedParameterChamber N 0 1 ∧
      IsEmbedding (polygon hn (γ ∘ w)) ∧
      v (polygon hn (γ ∘ w)) ≠ v unknot := by
  obtain ⟨n,hn,hbound,u,ordered,_,simple,rel,det⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hbound.trans hN)
  refine ⟨by omega,u k,ordered k,polygon_embedding _ _ (simple k),?_⟩
  exact fun eq => det ((hv _ _ (polygon_embedding _ _ (simple 0)) (rel k)).trans eq)

#print axioms polygon_eq_periodic
#print axioms polygon_embedding
#print axioms exact_count_of_detection
end
end KnotRemanence.Oriented.EndpointAudit
