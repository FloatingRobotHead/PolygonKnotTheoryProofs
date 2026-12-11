import ExteriorClosedCurves
import PullCornerHeights
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology OnePoint PullValue
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The descending clock on moving intervals and the prescribed signed heights
at marked visits fit into a single continuous periodic height, for arbitrary
real values at the finite marked set. -/
theorem periodic_height {A : Type*} [Finite A] (L : DescendingOutsideIntervals A)
    (interior : ∀ j, 0<L.left j ∧ L.right j<1) {V : Set ℝ} (fin : V.Finite)
    (inside : V ⊆ Ioo (0:ℝ) 1) (apart : Disjoint V L.outside) (g : ℝ → ℝ) :
    ∃ h : ℝ → ℝ, Continuous h ∧ Function.Periodic h 1 ∧
      (∀ t ∈ L.outside, h t = -t) ∧ ∀ t ∈ V, h t = g t := by
  classical
  let E := insert 0 (insert 1 V)
  have ef : E.Finite := (fin.insert _).insert _
  let k (t : ℝ) := if t∈V then g t else 0
  have out (t : ℝ) (ht : t ∈ L.outside) : t ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact ⟨(interior j).1.trans_le hj.1,hj.2.trans_lt (interior j).2⟩
  have dis : Disjoint E L.outside := by
    apply Set.disjoint_left.mpr
    rintro t (rfl|rfl|ht) ho
    · exact (lt_irrefl _) (out _ ho).1
    · exact (lt_irrefl _) (out _ ho).2
    · exact Set.disjoint_left.mp apart ht ho
  let v := L.outside.piecewise Neg.neg k
  have vo (t : ℝ) (ht : t ∈ L.outside) : v t = -t := Set.piecewise_eq_of_mem _ _ _ ht
  have ve (t : ℝ) (ht : t ∈ E) : v t = k t :=
    Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp dis ht)
  let U := L.outside ∪ E
  have cu : ContinuousOn v U :=
    (continuous_neg.continuousOn.congr vo).union_of_isClosed
      ((ef.continuousOn k).congr ve) L.outside_closed ef.isClosed
  let f : C(U,ℝ) := ⟨v ∘ Subtype.val,continuousOn_iff_continuous_restrict.mp cu⟩
  obtain ⟨w,hw⟩ := f.exists_restrict_eq (L.outside_closed.union ef.isClosed)
  have wv (t : ℝ) (ht : t ∈ U) : w t = v t := congrArg (fun W : C(U,ℝ) => W ⟨t,ht⟩) hw
  have ends : w 0 = w 1 := by
    have e0 : (0:ℝ) ∈ E := Or.inl rfl
    have e1 : (1:ℝ) ∈ E := Or.inr (Or.inl rfl)
    rw [wv _ (Or.inr e0),wv _ (Or.inr e1),ve _ e0,ve _ e1]
    have n0 : (0:ℝ)∉V := fun h => (lt_irrefl _) (inside h).1
    have n1 : (1:ℝ)∉V := fun h => (lt_irrefl _) (inside h).2
    simp [k,n0,n1]
  let W := AddCircle.liftIco 1 0 w
  let h (t : ℝ) := W (t : AddCircle (1:ℝ))
  have agree (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : h t = w t :=
    AddCircle.liftIco_zero_coe_apply ⟨ht.1.le,ht.2⟩
  refine ⟨h,(AddCircle.liftIco_zero_continuous ends w.continuous.continuousOn).comp
    (AddCircle.continuous_mk' (1:ℝ)),fun x => by unfold h;rw [AddCircle.coe_add_period],?_,?_⟩
  · intro t ht; rw [agree t (out t ht),wv _ (Or.inl ht),vo _ ht]
  · intro t ht
    have he : t ∈ E := Or.inr (Or.inr ht)
    rw [agree t (inside ht),wv _ (Or.inr he),ve _ he]
    simp [k,ht]

def siteValue {A : Type*} (L : DescendingOutsideIntervals A) (g : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if t ∈ L.outside then -t else g t

/-- For a common source clock, every corner whose signs agree with these
finite height prescriptions acquires an actual Euclidean ambient comparison. -/
theorem compare_corners {A : Type*} [Fintype A] (L : DescendingOutsideIntervals A)
    (in01 : ∀ j, 0<L.left j ∧ L.right j<1) {V : Set ℝ} (fin : V.Finite) (inside : V ⊆ Ioo (0:ℝ) 1)
    (apart : Disjoint V L.outside) (g : ℝ → ℝ)
    {m n : ℕ} (S : OneHole.PeriodicShadow m) (T : OneHole.PeriodicShadow n)
    {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane}
    (disk : DiskPeriod L r chart S.curve T.curve) (b : Fin m → Bool) (c : Fin n → Bool)
    (src : ∀ i, S.visit i ∈ V ∪ L.outside) (dst : ∀ j, T.visit j ∈ V ∪ L.outside)
    (sbit : fits S b (siteValue L g)) (tbit : fits T c (siteValue L g)) :
    AmbientRelated (closedSource 1 0 (S.lift b)) (closedSource 1 0 (T.lift c)) := by
  classical
  obtain ⟨h,ch,ph,clk,hg⟩ := periodic_height L in01 fin inside apart g
  have eval (t : ℝ) (mem : t∈V ∪ L.outside) : h t = siteValue L g t := by
    by_cases ho : t ∈ L.outside
    · simpa [siteValue,ho] using clk _ ho
    · simpa [siteValue,ho] using hg _ (mem.resolve_right ho)
  have fit {k : ℕ} (D : OneHole.PeriodicShadow k) (bits : Fin k → Bool)
      (vis : ∀ i, D.visit i ∈ V ∪ L.outside) (fb : fits D bits (siteValue L g)) : fits D bits h := by
    intro i
    simp only [eval _ (vis _)]
    exact fb i
  exact ambientRelated_trans (ambientRelated_symm (canonical_height S b h ch ph (fit S b src sbit)))
    (ambientRelated_trans (compare_closed S.smooth.continuous T.smooth.continuous h ch hr disk clk)
      (canonical_height T c h ch ph (fit T c dst tbit)))

#print axioms periodic_height
#print axioms compare_corners
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
