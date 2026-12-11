import StripNeighborhood
namespace KnotRemanence.Oriented.EdgeStrip
open Set Filter Topology GPVPositionedWord PullValue
open scoped ContDiff
noncomputable section

/-- The four visits consist of a clean edge from A to B and its transverse
partner at each end. Times use the based half-open period. -/
structure Selected {n : ℕ} (S : OneHole.PeriodicShadow n) where
  i : Fin n
  j : Fin n
  e : Bool
  different : i ≠ j
  before : S.visit (i,e) < S.visit (j,false)
  adjacent : ∀ k b, ¬(S.visit (i,e) < S.visit (k,b) ∧ S.visit (k,b) < S.visit (j,false))

def of_move {n : ℕ} {S : OneHole.PeriodicShadow n} {W : GPVPositionedWord} {sg : ℕ → Bool}
    {L : W.ActiveLabel ≃ Fin n} (D : Display W sg S L) (ho : W.Ordered)
    {a c : ℕ} {e : Bool} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hb : W.pos (a,e) < W.pos (c,false))
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬(W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false))) : Selected S := by
  let x : W.ActiveLabel := ⟨a,Finset.mem_union_left _ ha⟩
  let y : W.ActiveLabel := ⟨c,Finset.mem_union_right _ hc⟩
  have diff : L x ≠ L y := fun eq => ho.separate ha ((show a = c from congrArg Subtype.val (L.injective eq)).symm ▸ hc)
  refine ⟨L x,L y,e,diff,
    (D.order x y e false).mp hb,fun k b ⟨h,k'⟩ => ?_⟩
  obtain ⟨q,rfl⟩ := L.surjective k
  exact hi q.val (Finset.mem_union.mp q.property) b ⟨(D.order x q e b).mpr h,(D.order q y b false).mpr k'⟩

namespace Selected
variable {n : ℕ} {S : OneHole.PeriodicShadow n} (E : Selected S)
abbrev a := S.visit (E.i,E.e)
abbrev b := S.visit (E.j,false)
abbrev remote := S.visit (E.i,!E.e)
abbrev other := S.visit (E.j,true)
def core := Icc E.a E.b

theorem core_period : E.core ⊆ Ico (0:ℝ) 1 :=
  fun _ h => ⟨(S.inPeriod _).1.trans h.1,h.2.trans_lt (S.inPeriod _).2⟩

private theorem fiber {i : Fin n} {e : Bool} {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (eq : S.curve (S.visit (i,e)) = S.curve t) : t = S.visit (i,e) ∨ t = S.visit (i,!e) := by
  by_cases diff : S.visit (i,e) = t
  · exact Or.inl diff.symm
  · obtain ⟨k,b,h,h'⟩ := S.complete _ (S.inPeriod _) _ ht diff eq
    obtain rfl : i = k := congrArg Prod.fst (S.distinct h)
    obtain rfl : e = b := congrArg Prod.snd (S.distinct h)
    exact Or.inr h'

theorem core_fibers {s t : ℝ} (hs : s ∈ E.core) (ht : t ∈ Ico (0:ℝ) 1)
    (eq : S.curve s = S.curve t) : s = t ∨ (s=E.a ∧ t=E.remote) ∨ (s=E.b ∧ t=E.other) := by
  by_cases ne : s = t
  · exact Or.inl ne
  · obtain ⟨k,u,sk,tk⟩ := S.complete s (E.core_period hs) t ht ne eq
    by_cases left : s = E.a
    · obtain (h|h) := fiber ht (left ▸ eq)
      · exact (ne (left.trans h.symm)).elim
      · exact Or.inr (Or.inl ⟨left,h⟩)
    by_cases right : s = E.b
    · obtain (h|h) := fiber ht (right ▸ eq)
      · exact (ne (right.trans h.symm)).elim
      · exact Or.inr (Or.inr ⟨right,h⟩)
    exact (E.adjacent k u ⟨sk ▸ lt_of_le_of_ne hs.1 (Ne.symm left),sk ▸ lt_of_le_of_ne hs.2 right⟩).elim

theorem partner_outside {k : Fin n} {v : Bool} (left : (k,v) ≠ (E.i,E.e))
    (right : (k,v) ≠ (E.j,false)) : S.visit (k,v) ∉ E.core := by
  intro h
  exact E.adjacent k v ⟨lt_of_le_of_ne h.1 (S.distinct.ne left).symm,
    lt_of_le_of_ne h.2 (S.distinct.ne right)⟩

theorem remote_outside : E.remote ∉ E.core :=
  E.partner_outside (by cases E.e <;> simp) (fun h => E.different (congrArg Prod.fst h))
theorem other_outside : E.other ∉ E.core :=
  E.partner_outside (fun h => E.different (congrArg Prod.fst h).symm) (by simp)

theorem core_injective : InjOn S.curve E.core := by
  intro s hs t ht eq
  rcases E.core_fibers hs (E.core_period ht) eq with h|⟨_,rfl⟩|⟨_,rfl⟩
  · exact h
  · exact (E.remote_outside ht).elim
  · exact (E.other_outside ht).elim

private theorem pair_at (i : Fin n) (e : Bool) :
    S.curve (S.visit (i,e)) = S.curve (S.visit (i,!e)) := by
  cases e
  · exact S.pair i
  · exact (S.pair i).symm

def branch (t k : ℝ) (u : ℝ) := S.curve (t+k*u)
private theorem branch_smooth (t k : ℝ) : ContDiff ℝ ∞ (branch (S := S) t k) :=
  S.smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
private theorem branch_deriv (t k : ℝ) : deriv (branch (S := S) t k) 0 = k • deriv S.curve t := by
  let l := fun u : ℝ => t+k*u
  have inner : HasDerivAt l k 0 := by
    convert (hasDerivAt_const (0:ℝ) t).add ((hasDerivAt_id (0:ℝ)).const_mul k) using 1
    · rfl
    · simp
  change deriv (S.curve ∘ l) 0 = _
  exact (HasDerivAt.scomp_of_eq (h := l) 0 (S.smooth.differentiable (by simp) t).hasDerivAt
    inner (by simp [l])).deriv

/-- One coordinate map simultaneously straightens the entire chosen edge
and the two nonlinear transverse branches at its endpoints. The orientation
of the second fiber is chosen from the actual two determinants. -/
theorem chart :
    ∃ (k : ℝ) (C : OpenPartialHomeomorph Plane Plane), (k = 1 ∨ k = -1) ∧
      E.core ×ˢ ({0} : Set ℝ) ⊆ C.source ∧ ContDiff ℝ ∞ (C : Plane → Plane) ∧
      (∀ p ∈ C.source, jac C p ≠ 0) ∧ (∀ q ∈ C.target, ContDiffAt ℝ ∞ (C.symm : Plane → Plane) q) ∧
      (∀ x, C (x,0) = S.curve x) ∧ (∀ u, C (E.a,u) = S.curve (E.remote+u)) ∧
      (∀ u, C (E.b,u) = S.curve (E.other+k*u)) := by
  let A := pullPlaneDet (deriv S.curve E.a) (deriv S.curve E.remote)
  let B := pullPlaneDet (deriv S.curve E.b) (deriv S.curve E.other)
  have hA : A ≠ 0 := by
    cases h : E.e
    · simpa [A,a,remote,h] using S.transverse E.i
    · have swap (u v : Plane) : pullPlaneDet u v = -pullPlaneDet v u := by unfold pullPlaneDet; ring
      simpa only [A,a,remote,h,Bool.not_true,swap (deriv S.curve (S.visit (E.i,true))) _,
        neg_ne_zero] using S.transverse E.i
  have hB : B ≠ 0 := S.transverse _
  let k : ℝ := if 0 < A*B then 1 else -1
  have sign : k=1 ∨ k= -1 := by unfold k; split <;> simp
  have pos : 0 < A*(k*B) := by
    by_cases p : 0<A*B
    · simp [k,p]
    · have hn := lt_of_le_of_ne (le_of_not_gt p) (mul_ne_zero hA hB)
      simp [k,p]; linarith
  let g := branch (S := S) E.remote 1
  let h := branch (S := S) E.other k
  have ds : 0 < pullPlaneDet (deriv S.curve E.a) (deriv g 0) *
      pullPlaneDet (deriv S.curve E.b) (deriv h 0) := by
    simp only [g,h,branch_deriv,one_smul]
    have scale (u v : Plane) : pullPlaneDet u (k • v) = k * pullPlaneDet u v := by
      simp [pullPlaneDet]; ring
    rw [scale]; exact pos
  obtain ⟨C,eq,inc,d,invs,axis,l,r⟩ := two_ended_chart S.smooth (branch_smooth _ _) (branch_smooth _ _)
    E.before (fun x _ => S.regular x) E.core_injective
    (by simpa [branch] using pair_at (S := S) E.i E.e)
    (by simpa [branch] using S.pair E.j) ds
  refine ⟨k,C,sign,inc,?_,d,invs,axis,?_,r⟩
  · rw [eq]; exact smooth S.smooth (branch_smooth _ _) (branch_smooth _ _) _ _
  · simpa [g,branch] using l

end Selected
end
end KnotRemanence.Oriented.EdgeStrip
