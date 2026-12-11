module

public import KnotRemanence.AxialTripleAvoidance

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def triangleAxis {I : Type*} (p : I → Point3) (q : Fin 3 → I) (N : Point3) : ℝ :=
  scalarTriple (p (q 1)-p (q 0)) (p (q 2)-p (q 0)) N

def edgePairAxis {I : Type*} (p : I → Point3) (q : Fin 4 → I) (N : Point3) : ℝ :=
  scalarTriple (p (q 1)-p (q 0)) (p (q 3)-p (q 2)) N

def edgePairVolume {I : Type*} (p : I → Point3) (q : Fin 4 → I) : ℝ :=
  edgePairAxis p q (p (q 2)-p (q 0))

def firstEdgePair {I : Type*} (q : Fin 6 → I) : Fin 4 → I := ![q 0,q 1,q 2,q 3]

def sixVertexTest {I : Type*} (p : I → Point3) (q : Fin 6 → I) (N : Point3) : ℝ :=
  axialConcurrenceTest (p (q 0)) (p (q 2)) (p (q 4)) (p (q 1)-p (q 0))
    (p (q 3)-p (q 2)) (p (q 5)-p (q 4)) N

/-- A projection direction for the complete finite candidate pool. The
six-vertex tests cover the case where three edges use disjoint vertices. -/
structure GaussAxis {I : Type*} (p : I → Point3) (N : Point3) : Prop where
  nonzero : N ≠ 0
  triangles : ∀ q : Fin 3 → I, Function.Injective q → triangleAxis p q N ≠ 0
  directions : ∀ q : Fin 4 → I,
    crossProduct (p (q 1)-p (q 0)) (p (q 3)-p (q 2)) ≠ 0 → edgePairAxis p q N ≠ 0
  triples : ∀ q : Fin 6 → I, Function.Injective q →
    edgePairVolume p (firstEdgePair q) ≠ 0 → sixVertexTest p q N ≠ 0

theorem crossProduct_smul_self_zero (u : Point3) (s : ℝ) : crossProduct u (s • u) = 0 := by
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring

theorem triangleAxis_ne_zero_of_smul_contra (A B C N : Point3)
    (h : scalarTriple (B-A) (C-A) N ≠ 0)
    (s : ℝ) (hs : C-A = s • (B-A)) : False := by
  apply h
  rw [hs]
  simp [scalarTriple]
  ring

theorem exists_gaussAxis {I : Type*} [Fintype I] (p : I → Point3) (hp : Function.Injective p)
    (htr : ∀ q : Fin 3 → I, Function.Injective q →
      crossProduct (p (q 1)-p (q 0)) (p (q 2)-p (q 0)) ≠ 0) :
    ∃ N, GaussAxis p N := by
  classical
  let Q₃ := {q : Fin 3 → I // Function.Injective q}
  let Q₄ := {q : Fin 4 → I // crossProduct (p (q 1)-p (q 0)) (p (q 3)-p (q 2)) ≠ 0}
  let Q₆ := {q : Fin 6 → I // Function.Injective q ∧ edgePairVolume p (firstEdgePair q) ≠ 0}
  let f : (Q₃ ⊕ Q₄) ⊕ Q₆ → Point3 → ℝ :=
    Sum.elim (Sum.elim (fun q => triangleAxis p q.val) (fun q => edgePairAxis p q.val))
      (fun q => sixVertexTest p q.val)
  have ha (e : (Q₃ ⊕ Q₄) ⊕ Q₆) : AnalyticOnNhd ℝ (f e) univ := by
    rcases e with (q | q) | q
    · exact triple_in_axis_analytic _ _
    · exact triple_in_axis_analytic _ _
    · exact axialConcurrenceTest_analytic _ _ _ _ _ _
  have hne (e : (Q₃ ⊕ Q₄) ⊕ Q₆) : ∃ N, f e N ≠ 0 := by
    rcases e with (q | q) | ⟨q,hq,hv⟩
    · exact ⟨_, (triple_crossProduct_pos _ _ (htr q.val q.property)).ne'⟩
    · exact ⟨_, (triple_crossProduct_pos _ _ q.property).ne'⟩
    · change ∃ N, sixVertexTest p q N ≠ 0
      unfold sixVertexTest
      apply axialConcurrenceTest_skew_nonzero
      · exact hv
      · exact sub_ne_zero.mpr (hp.ne (hq.ne (by decide : (5 : Fin 6) ≠ 4)))
      · rintro ⟨s,k,hs,hk⟩
        let a : Fin 3 → Fin 6 := ![0,1,4]
        have ha : Function.Injective a := by decide
        have hn := htr (q ∘ a) (hq.comp ha)
        change crossProduct (p (q 1)-p (q 0)) (p (q 4)-p (q 0)) ≠ 0 at hn
        exact hn (hs.symm ▸ crossProduct_smul_self_zero _ s)
      · rintro ⟨s,k,hs,hk⟩
        let a : Fin 3 → Fin 6 := ![2,3,4]
        have ha : Function.Injective a := by decide
        have hn := htr (q ∘ a) (hq.comp ha)
        change crossProduct (p (q 3)-p (q 2)) (p (q 4)-p (q 2)) ≠ 0 at hn
        have he : p (q 4)-p (q 2) = s • (p (q 3)-p (q 2)) := by
          linear_combination (norm := abel) hs
        rw [he,crossProduct_smul_self_zero] at hn
        exact hn rfl
  obtain ⟨N,hn,hf⟩ := exists_common_analytic_axis f ha hne
  exact ⟨N,hn,fun q hq => hf (.inl (.inl ⟨q,hq⟩)),
    fun q hq => hf (.inl (.inr ⟨q,hq⟩)),fun q hq hv => hf (.inr ⟨q,hq,hv⟩)⟩

/-- At a wall where there is at most one coplanar four-vertex support,
a triple of vertex-disjoint edges cannot project to three concurrent
lines for a direction satisfying the finite tests. -/
theorem GaussAxis.no_sixVertex_concurrence {I : Type*} {p : I → Point3} {N : Point3}
    (g : GaussAxis p N)
    (hwall : ∀ q r : Fin 4 → I, Function.Injective q → Function.Injective r →
      edgePairVolume p q = 0 → edgePairVolume p r = 0 → range q = range r)
    (q : Fin 6 → I) (hq : Function.Injective q) (s t u h k : ℝ)
    (he : edgePoint (p (q 0)) (p (q 1)) s =
      edgePoint (p (q 2)) (p (q 3)) t + h • N)
    (hf : edgePoint (p (q 0)) (p (q 1)) s =
      edgePoint (p (q 4)) (p (q 5)) u + k • N) : False := by
  by_cases hv : edgePairVolume p (firstEdgePair q) = 0
  · let perm : Fin 6 ≃ Fin 6 := Equiv.swap 2 4 |>.trans (Equiv.swap 3 5)
    let r := q ∘ perm
    have hr := hq.comp perm.injective
    have hne : edgePairVolume p (firstEdgePair r) ≠ 0 := by
      intro hw
      let a : Fin 4 → Fin 6 := ![0,1,2,3]
      have ha : Function.Injective a := by decide
      have hcomp (f : Fin 6 → I) : firstEdgePair f = f ∘ a := by
        funext i
        fin_cases i <;> rfl
      have hra : Function.Injective (firstEdgePair r) := hcomp r ▸ hr.comp ha
      have hqa : Function.Injective (firstEdgePair q) := hcomp q ▸ hq.comp ha
      have hm := hwall _ _ hqa hra hv hw
      have hmem : q 2 ∈ range (firstEdgePair q) := ⟨2,rfl⟩
      rw [hm] at hmem
      obtain ⟨i,hi⟩ := hmem
      rw [hcomp r] at hi
      have h : perm (a i) = 2 := hq hi
      have hn (j : Fin 4) : perm (a j) ≠ 2 := by fin_cases j <;> decide
      exact hn i h
    exact g.triples r hr hne (axialConcurrenceTest_of_coordinates
      (p (q 0)) (p (q 4)) (p (q 2)) (p (q 1)-p (q 0)) (p (q 5)-p (q 4))
      (p (q 3)-p (q 2)) N s u k t h hf he)
  · exact g.triples q hq hv (axialConcurrenceTest_of_coordinates
      (p (q 0)) (p (q 2)) (p (q 4)) (p (q 1)-p (q 0)) (p (q 3)-p (q 2))
      (p (q 5)-p (q 4)) N s t h u k he hf)

end
end KnotRemanence
