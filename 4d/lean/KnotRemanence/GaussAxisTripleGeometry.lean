module

public import KnotRemanence.GaussAxisPairGeometry

@[expose] public section
namespace KnotRemanence
open Set

theorem GaussAxis.projected_incident_interiors_disjoint {I : Type*} {p : I → Point3}
    {N : Point3} (g : GaussAxis p N) (j : Fin 3) {a b c : I} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (s t : ℝ) (hs : s ≠ 0) :
    axialProject N j (edgePoint (p a) (p b) s) ≠
      axialProject N j (edgePoint (p a) (p c) t) := by
  intro he
  rw [axialProject_edgePoint,axialProject_edgePoint] at he
  let A := axialProject N j (p a)
  let B := axialProject N j (p b)
  let C := axialProject N j (p c)
  change A+s • (B-A) = A+t • (C-A) at he
  have hE : s • (B-A) = t • (C-A) := add_left_cancel he
  have hdet := g.triangles ![a,b,c] (three_indices_injective a b c hab hac hbc)
  have hne : scalarTriple (B-A) (C-A) N ≠ 0 := by
    unfold A B C
    rw [triangleAxis_project]
    exact hdet
  have h₁ : scalarTriple (s • (B-A)) (C-A) N = s*scalarTriple (B-A) (C-A) N := by
    simp only [scalarTriple,Pi.smul_apply,smul_eq_mul]
    ring
  have h₂ : scalarTriple (t • (C-A)) (C-A) N = 0 := by
    simp only [scalarTriple,Pi.smul_apply,smul_eq_mul]
    ring
  exact mul_ne_zero hs hne (h₁.symm.trans ((congrArg (fun v => scalarTriple v (C-A) N) hE).trans h₂))

theorem GaussAxis.interior_intersection_disjoint_indices {I : Type*} {p : I → Point3}
    {N : Point3} (g : GaussAxis p N) (j : Fin 3) {a b c d : I} (hab : a ≠ b) (hcd : c ≠ d)
    (hsets : ({a,b} : Set I) ≠ {c,d}) {s t : ℝ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (he : axialProject N j (edgePoint (p a) (p b) s) =
      axialProject N j (edgePoint (p c) (p d) t)) :
    Function.Injective (![a,b,c,d] : Fin 4 → I) := by
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := fun h => hsets (by rw [h])
    exact (g.projected_incident_interiors_disjoint j hab hcd hbd s t hs.1.ne' he).elim
  by_cases had : a = d
  · subst d
    have hbc : b ≠ c := fun h => hsets (by subst c; ext v; simp [or_comm])
    rw [edgePoint_reverse (p c) (p a)] at he
    exact (g.projected_incident_interiors_disjoint j hab hcd.symm hbc s (1-t) hs.1.ne' he).elim
  by_cases hbc : b = c
  · subst c
    have had : a ≠ d := fun h => hsets (by subst d; ext v; simp [or_comm])
    rw [edgePoint_reverse (p a) (p b)] at he
    exact (g.projected_incident_interiors_disjoint j hab.symm hcd had (1-s) t
      (sub_ne_zero.mpr hs.2.ne') he).elim
  by_cases hbd : b = d
  · subst d
    have hac' : a ≠ c := fun h => hsets (by rw [h])
    rw [edgePoint_reverse (p a) (p b),edgePoint_reverse (p c) (p b)] at he
    exact (g.projected_incident_interiors_disjoint j hab.symm hcd.symm hac' (1-s) (1-t)
      (sub_ne_zero.mpr hs.2.ne') he).elim
  exact four_indices_injective a b c d hab hac had hbc hbd hcd

/-- Combining the incident-pair test and the skew six-point test rules out
any coincident interior crossing ends from distinct candidate edges. -/
theorem GaussAxis.no_three_interior_edges {I : Type*} {p : I → Point3} {N : Point3}
    (g : GaussAxis p N) (j : Fin 3) (hj : N j ≠ 0)
    (hwall : ∀ q r : Fin 4 → I, Function.Injective q → Function.Injective r →
      edgePairVolume p q = 0 → edgePairVolume p r = 0 → range q = range r)
    {a b c d e f : I} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hAB : ({a,b} : Set I) ≠ {c,d}) (hAC : ({a,b} : Set I) ≠ {e,f})
    (hBC : ({c,d} : Set I) ≠ {e,f}) {s t u : ℝ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (he : axialProject N j (edgePoint (p a) (p b) s) =
      axialProject N j (edgePoint (p c) (p d) t))
    (hf : axialProject N j (edgePoint (p a) (p b) s) =
      axialProject N j (edgePoint (p e) (p f) u)) : False := by
  have hi₁ := g.interior_intersection_disjoint_indices j hab hcd hAB hs ht he
  have hi₂ := g.interior_intersection_disjoint_indices j hab hef hAC hs hu hf
  have hi₃ := g.interior_intersection_disjoint_indices j hcd hef hBC ht hu (he.symm.trans hf)
  have hn₁ (i k : Fin 4) (h : i ≠ k) :
      (![a,b,c,d] : Fin 4 → I) i ≠ ![a,b,c,d] k := hi₁.ne h
  have hn₂ (i k : Fin 4) (h : i ≠ k) :
      (![a,b,e,f] : Fin 4 → I) i ≠ ![a,b,e,f] k := hi₂.ne h
  have hn₃ (i k : Fin 4) (h : i ≠ k) :
      (![c,d,e,f] : Fin 4 → I) i ≠ ![c,d,e,f] k := hi₃.ne h
  have hac : a ≠ c := hn₁ 0 2 (by decide)
  have had : a ≠ d := hn₁ 0 3 (by decide)
  have hbc : b ≠ c := hn₁ 1 2 (by decide)
  have hbd : b ≠ d := hn₁ 1 3 (by decide)
  have hae : a ≠ e := hn₂ 0 2 (by decide)
  have haf : a ≠ f := hn₂ 0 3 (by decide)
  have hbe : b ≠ e := hn₂ 1 2 (by decide)
  have hbf : b ≠ f := hn₂ 1 3 (by decide)
  have hce : c ≠ e := hn₃ 0 2 (by decide)
  have hcf : c ≠ f := hn₃ 0 3 (by decide)
  have hde : d ≠ e := hn₃ 1 2 (by decide)
  have hdf : d ≠ f := hn₃ 1 3 (by decide)
  have hinj : Function.Injective (![a,b,c,d,e,f] : Fin 6 → I) := by
    intro i k h
    fin_cases i <;> fin_cases k <;> simp_all
  obtain ⟨h,he⟩ := (axialProject_eq_iff N j hj _ _).mp he
  obtain ⟨k,hf⟩ := (axialProject_eq_iff N j hj _ _).mp hf
  exact g.no_sixVertex_concurrence hwall ![a,b,c,d,e,f] hinj s t u h k he hf

end KnotRemanence
