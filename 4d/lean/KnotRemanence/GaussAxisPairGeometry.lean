module

public import KnotRemanence.GenericGaussAxis
public import KnotRemanence.AxialCandidateDiagrams

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

theorem edgePoint_zero (A B : Point3) : edgePoint A B 0 = A := by simp [edgePoint]

theorem edgePoint_one (A B : Point3) : edgePoint A B 1 = B := by simp [edgePoint]

theorem edgePoint_reverse (A B : Point3) (s : ℝ) : edgePoint A B s = edgePoint B A (1-s) := by
  funext i
  simp [edgePoint]
  ring

theorem axialProject_edgePoint (N : Point3) (j : Fin 3) (A B : Point3) (s : ℝ) :
    axialProject N j (edgePoint A B s) =
      edgePoint (axialProject N j A) (axialProject N j B) s := by
  funext i
  simp [axialProject,edgePoint,add_div,mul_div_assoc,sub_div]
  ring

theorem triangleAxis_project (A B C N : Point3) (j : Fin 3) :
    scalarTriple (axialProject N j B-axialProject N j A)
      (axialProject N j C-axialProject N j A) N = scalarTriple (B-A) (C-A) N := by
  simp only [axialProject,scalarTriple,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem GaussAxis.projected_vertex_off_other_line {I : Type*} {p : I → Point3} {N : Point3}
    (g : GaussAxis p N) (j : Fin 3) {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s : ℝ) :
    axialProject N j (p c) ≠ axialProject N j (edgePoint (p a) (p b) s) := by
  intro h
  have htr := g.triangles ![a,b,c] (three_indices_injective a b c hab hac hbc)
  change scalarTriple (p b-p a) (p c-p a) N ≠ 0 at htr
  rw [axialProject_edgePoint] at h
  have he : axialProject N j (p c)-axialProject N j (p a) =
      s • (axialProject N j (p b)-axialProject N j (p a)) := by
    unfold edgePoint at h
    linear_combination (norm := abel) h
  exact triangleAxis_ne_zero_of_smul_contra _ _ _ _
    (by rwa [triangleAxis_project]) _ he

theorem GaussAxis.parallel_lines_project_disjoint {I : Type*} {p : I → Point3} {N : Point3}
    (g : GaussAxis p N) (hp : Function.Injective p) (j : Fin 3) (hj : N j ≠ 0)
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcross : crossProduct (p b-p a) (p d-p c) = 0) :
    SegmentsProjectDisjoint (axialProject N j) (p a) (p b) (p c) (p d) := by
  classical
  have hu : p b-p a ≠ 0 := sub_ne_zero.mpr (hp.ne hab.symm)
  have hex : ∃ k : ℝ, k • (p b-p a) = p d-p c := by
    by_contra! h
    have he : LinearIndependent ℝ ![p b-p a,p d-p c] := (LinearIndependent.pair_iff' hu).mpr h
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr he) hcross
  obtain ⟨k,hk⟩ := hex
  intro s _ t _ h
  obtain ⟨z,hz⟩ := (axialProject_eq_iff N j hj _ _).mp h
  change p a+s • (p b-p a) = p c+t • (p d-p c)+z • N at hz
  rw [← hk,smul_smul] at hz
  have hw : p c = edgePoint (p a) (p b) (s-t*k)+(-z) • N := by
    unfold edgePoint
    rw [sub_smul,neg_smul]
    linear_combination (norm := abel) -hz
  exact g.projected_vertex_off_other_line j hab hac hbc _ ((axialProject_eq_iff N j hj _ _).mpr ⟨_,hw⟩)

/-- A nonincident candidate pair either crosses transversely in its two
open interiors or has disjoint closed projections. In particular a parallel
pair and an apparent endpoint hit cannot cause a changing crossing count. -/
theorem GaussAxis.pair_regular {I : Type*} {p : I → Point3} {N : Point3}
    (g : GaussAxis p N) (hp : Function.Injective p) (j : Fin 3) (hj : N j ≠ 0)
    {a b c d : I} (hq : Function.Injective (![a,b,c,d] : Fin 4 → I)) :
    SegmentsProjectDisjoint (axialProject N j) (p a) (p b) (p c) (p d) ∨
      (AxialCross.determinant N (p a) (p b) (p c) (p d) ≠ 0 ∧
      AxialCross.first N (p a) (p b) (p c) (p d) ∈ Ioo 0 1 ∧
      AxialCross.second N (p a) (p b) (p c) (p d) ∈ Ioo 0 1) := by
  have hne (i k : Fin 4) (h : i ≠ k) : (![a,b,c,d] : Fin 4 → I) i ≠ ![a,b,c,d] k := hq.ne h
  have hab : a ≠ b := hne 0 1 (by decide)
  have hac : a ≠ c := hne 0 2 (by decide)
  have had : a ≠ d := hne 0 3 (by decide)
  have hbc : b ≠ c := hne 1 2 (by decide)
  have hbd : b ≠ d := hne 1 3 (by decide)
  have hcd : c ≠ d := hne 2 3 (by decide)
  by_cases hcross : crossProduct (p b-p a) (p d-p c) = 0
  · exact Or.inl (g.parallel_lines_project_disjoint hp j hj hab hac hbc hcross)
  by_cases hsep : SegmentsProjectDisjoint (axialProject N j) (p a) (p b) (p c) (p d)
  · exact Or.inl hsep
  · have hδ : AxialCross.determinant N (p a) (p b) (p c) (p d) ≠ 0 :=
      g.directions ![a,b,c,d] hcross
    unfold SegmentsProjectDisjoint at hsep
    push_neg at hsep
    obtain ⟨s,hs,t,ht,he⟩ := hsep
    obtain ⟨rfl,rfl⟩ := (AxialCross.projected_intersection_iff N _ _ _ _ j hj hδ s t).mp he
    refine Or.inr ⟨hδ,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · apply lt_of_le_of_ne hs.1
      intro hn
      rw [← hn,edgePoint_zero] at he
      exact g.projected_vertex_off_other_line j hcd hac.symm had.symm _ he
    · apply lt_of_le_of_ne hs.2
      intro hn
      rw [hn,edgePoint_one] at he
      exact g.projected_vertex_off_other_line j hcd hbc.symm hbd.symm _ he
    · apply lt_of_le_of_ne ht.1
      intro hn
      rw [← hn,edgePoint_zero] at he
      exact g.projected_vertex_off_other_line j hab hac hbc _ he.symm
    · apply lt_of_le_of_ne ht.2
      intro hn
      rw [hn,edgePoint_one] at he
      exact g.projected_vertex_off_other_line j hab had hbd _ he.symm

end
end KnotRemanence
