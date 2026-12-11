module

public import KnotRemanence.AmbientIsotopy
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I E : Type*} [Fintype I]

/-- Enumerate the vertices by successive applications of the successor, from
an arbitrary chosen initial vertex. -/
def CyclicPolygon.orbitEnumeration (P : CyclicPolygon I E) (a : I) :
    Fin (Fintype.card I) ≃ I := by
  classical
  have hc : Equiv.Perm.IsCycleOn P.next (↑(Finset.univ : Finset I) : Set I) := by
    rw [Finset.coe_univ]
    refine ⟨P.next.bijective.bijOn_univ, ?_⟩
    intro i _ j _
    obtain ⟨m,hm⟩ := P.connected i j
    exact ⟨(m : ℤ), by
      rw [zpow_natCast]
      exact hm⟩
  refine Equiv.ofBijective (fun i => (P.next ^ i.val) a) ⟨?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact hc.injOn_pow_apply (Finset.mem_univ a) (by simpa using i.isLt)
      (by simpa using j.isLt) hij
  · intro b
    obtain ⟨m,hm,hb⟩ := hc.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
    exact ⟨⟨m,by simpa using hm⟩,hb⟩

theorem CyclicPolygon.orbitEnumeration_apply (P : CyclicPolygon I E) (a : I)
    (i : Fin (Fintype.card I)) : P.orbitEnumeration a i = (P.next ^ i.val) a := rfl

theorem CyclicPolygon.orbitEnumeration_next (P : CyclicPolygon I E) (a i : I) :
    ((P.orbitEnumeration a).symm (P.next i)).val =
      ((P.orbitEnumeration a).symm i).val.succ % Fintype.card I := by
  classical
  let e := P.orbitEnumeration a
  let j := e.symm i
  have hcard : 0 < Fintype.card I := by have := P.at_least_three; omega
  let k : Fin (Fintype.card I) := ⟨j.val.succ % Fintype.card I, Nat.mod_lt _ hcard⟩
  suffices h : e k = P.next i by
    change (e.symm (P.next i)).val = k.val
    rw [← h,e.symm_apply_apply]
  have hc : Equiv.Perm.IsCycleOn P.next (↑(Finset.univ : Finset I) : Set I) := by
    rw [Finset.coe_univ]
    refine ⟨P.next.bijective.bijOn_univ, ?_⟩
    intro b _ c _
    obtain ⟨m,hm⟩ := P.connected b c
    exact ⟨(m : ℤ), by
      rw [zpow_natCast]
      exact hm⟩
  change P.orbitEnumeration a k = P.next i
  rw [P.orbitEnumeration_apply]
  have hj : (P.next ^ j.val) a = i :=
    (P.orbitEnumeration_apply a j).symm.trans (e.apply_symm_apply i)
  have hstep : (P.next ^ j.val.succ) a = P.next i := by
    rw [Nat.succ_eq_add_one,pow_succ',Equiv.Perm.mul_apply,hj]
  rw [← hstep]
  exact (hc.pow_apply_eq_pow_apply (Finset.mem_univ a)).2 (by
    simpa [k] using Nat.mod_modEq (j.val.succ) (Fintype.card I))

variable [TopologicalSpace I] [DiscreteTopology I]

def CyclicPolygon.edgeClock (P : CyclicPolygon I E) (a : I)
    (x : I × unitInterval) : AddCircle (Fintype.card I : ℝ) :=
  (((P.orbitEnumeration a).symm x.1).val + (x.2 : ℝ) : ℝ)

theorem CyclicPolygon.edgeClock_normalize (P : CyclicPolygon I E) (a : I)
    (x : I × unitInterval) : P.edgeClock a (edgeNormalize P.next x) = P.edgeClock a x := by
  by_cases hx : x.2 = 1
  · let m := ((P.orbitEnumeration a).symm x.1).val
    have hm : m < Fintype.card I := ((P.orbitEnumeration a).symm x.1).isLt
    have hsucc : m.succ ≤ Fintype.card I := by omega
    simp [edgeNormalize,hx,edgeClock,P.orbitEnumeration_next]
    change (↑((m.succ % Fintype.card I : ℕ) : ℝ) : AddCircle (Fintype.card I : ℝ)) =
      ↑((m : ℝ) + 1 : ℝ)
    by_cases h : m.succ < Fintype.card I
    · rw [Nat.mod_eq_of_lt h,Nat.cast_succ]
    · have he : m.succ = Fintype.card I := by omega
      rw [he,Nat.mod_self,Nat.cast_zero,← Nat.cast_succ,he]
      simpa using (AddCircle.coe_add_period (Fintype.card I : ℝ) 0).symm
  · simp [edgeNormalize,hx]

theorem CyclicPolygon.edgeClock_compatible (P : CyclicPolygon I E) (a : I)
    (x y : I × unitInterval) (h : cyclicEdgeSetoid P.next x y) :
    P.edgeClock a x = P.edgeClock a y := by
  change edgeNormalize P.next x = edgeNormalize P.next y at h
  rw [← P.edgeClock_normalize a x, ← P.edgeClock_normalize a y,h]

theorem CyclicPolygon.edgeClock_eq_of_normalized (P : CyclicPolygon I E) (a : I)
    (x y : I × unitInterval) (hx : x.2 ≠ 1) (hy : y.2 ≠ 1)
    (h : P.edgeClock a x = P.edgeClock a y) : x = y := by
  have hcard : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card I by have := P.at_least_three; omega)
  let : Fact (0 < (Fintype.card I : ℝ)) := ⟨hcard⟩
  let e := (P.orbitEnumeration a).symm
  have hmem (z : I × unitInterval) (hz : z.2 ≠ 1) :
      ((e z.1).val : ℝ) + z.2.val ∈ Ico 0 (0 + (Fintype.card I : ℝ)) := by
    have hlo : (0:ℝ) ≤ (e z.1).val := Nat.cast_nonneg _
    have hhi : ((e z.1).val : ℝ) + 1 ≤ Fintype.card I := by
      exact_mod_cast (e z.1).isLt
    have hlt : z.2.val < 1 := lt_of_le_of_ne z.2.property.2
      (fun he => hz (Subtype.ext he))
    exact ⟨add_nonneg hlo z.2.property.1, by linarith⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem x hx) (hmem y hy)).mp h
  have hf (z : I × unitInterval) (hz : z.2 ≠ 1) :
      ⌊((e z.1).val : ℝ) + z.2.val⌋₊ = (e z.1).val := by
    apply (Nat.floor_eq_iff (hmem z hz).1).2
    exact ⟨by linarith [z.2.property.1], add_lt_add_right
      (lt_of_le_of_ne z.2.property.2 (fun he => hz (Subtype.ext he))) _⟩
  have hnum := congrArg Nat.floor he
  rw [hf x hx,hf y hy] at hnum
  have hxy : x.1 = y.1 := e.injective (Fin.ext hnum)
  refine Prod.ext hxy (Subtype.ext ?_)
  rw [hxy] at he
  exact add_left_cancel he

def CyclicPolygon.polygonClock (P : CyclicPolygon I E) (a : I) :
    CyclicEdgeDomain P.next → AddCircle (Fintype.card I : ℝ) :=
  Quotient.lift (P.edgeClock a) (P.edgeClock_compatible a)

theorem CyclicPolygon.polygonClock_bijective (P : CyclicPolygon I E) (a : I) :
    Function.Bijective (P.polygonClock a) := by
  have hn (x : I × unitInterval) : (edgeNormalize P.next x).2 ≠ 1 := by
    by_cases h : x.2 = 1 <;> simp [edgeNormalize,h]
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun u v h => Quotient.sound ?_)
    change edgeNormalize P.next u = edgeNormalize P.next v
    apply P.edgeClock_eq_of_normalized a _ _ (hn u) (hn v)
    rw [P.edgeClock_normalize,P.edgeClock_normalize]
    exact h
  · intro z
    let : Fact (0 < (Fintype.card I : ℝ)) :=
      ⟨by exact_mod_cast (show 0 < Fintype.card I by have := P.at_least_three; omega)⟩
    let r := AddCircle.equivIco (Fintype.card I : ℝ) 0 z
    have hr : (r : ℝ) < Fintype.card I := by simpa using r.property.2
    let j : Fin (Fintype.card I) := ⟨⌊(r : ℝ)⌋₊,(Nat.floor_lt r.property.1).2 hr⟩
    let t : unitInterval := ⟨(r : ℝ) - j.val,sub_nonneg.mpr (Nat.floor_le r.property.1),
      by linarith [Nat.lt_floor_add_one (r : ℝ)]⟩
    refine ⟨Quotient.mk _ (P.orbitEnumeration a j,t), ?_⟩
    change P.edgeClock a (P.orbitEnumeration a j,t) = z
    unfold edgeClock
    simp only [Equiv.symm_apply_apply]
    convert (AddCircle.coe_equivIco (p := (Fintype.card I : ℝ)) (a := 0) (y := z)) using 2
    change (j.val : ℝ) + ((r : ℝ) - j.val) = r
    ring

theorem CyclicPolygon.polygonClock_continuous (P : CyclicPolygon I E) (a : I) :
    Continuous (P.polygonClock a) := by
  apply Continuous.quotient_lift _ (P.edgeClock_compatible a)
  have hi : Continuous (fun i : I => (((P.orbitEnumeration a).symm i).val : ℝ)) :=
    continuous_of_discreteTopology
  exact (AddCircle.continuous_mk' (Fintype.card I : ℝ)).comp ((hi.comp continuous_fst).add continuous_snd.subtype_val)

def CyclicPolygon.circleDomain (P : CyclicPolygon I E) (a : I) :
    CyclicEdgeDomain P.next ≃ₜ Circle :=
  (IsEmbedding.toHomeomorphOfSurjective
    ((P.polygonClock_continuous a).isClosedEmbedding (P.polygonClock_bijective a).1).isEmbedding
    (P.polygonClock_bijective a).2).trans
    (AddCircle.homeomorphCircle (by exact_mod_cast (show Fintype.card I ≠ 0 by
      have := P.at_least_three; omega)))

def CyclicPolygon.circleParametrization [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CyclicPolygon I E) (a : I) : Circle → E :=
  P.realization ∘ (P.circleDomain a).symm

theorem CyclicPolygon.circleParametrization_isClosedEmbedding
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CyclicPolygon I E) (a : I) (hp : P.HasSimpleEdges) :
    IsClosedEmbedding (P.circleParametrization a) :=
  (P.realization_isClosedEmbedding hp).comp (P.circleDomain a).symm.isClosedEmbedding

theorem CyclicPolygon.circleParametrization_range
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CyclicPolygon I E) (a : I) : range (P.circleParametrization a) = P.trace := by
  rw [← P.realization_range, CyclicPolygon.circleParametrization, range_comp,
    (P.circleDomain a).symm.surjective.range_eq, image_univ]

def CyclicPolygon.asParametrizedKnot (P : CyclicPolygon I (Fin 3 → ℝ))
    (a : I) (hp : P.HasSimpleEdges) : ParametrizedKnot :=
  ⟨P.circleParametrization a,(P.circleParametrization_isClosedEmbedding a hp).isEmbedding⟩

end
end KnotRemanence
