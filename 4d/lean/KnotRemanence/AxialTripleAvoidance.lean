module

public import KnotRemanence.AxialGauss

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def axialBasisVector (U V W x : Point3) : Point3 := x 0 • U + x 1 • V + x 2 • W

theorem axialBasisVector_triple (U V W x y z : Point3) :
    scalarTriple (axialBasisVector U V W x) (axialBasisVector U V W y)
      (axialBasisVector U V W z) = scalarTriple U V W * scalarTriple x y z := by
  simp only [axialBasisVector,scalarTriple,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem exists_axialBasisVector (U V W p : Point3) (h : scalarTriple U V W ≠ 0) :
    ∃ x : Point3, p = axialBasisVector U V W x :=
  ⟨![scalarTriple p V W / scalarTriple U V W,
      scalarTriple U p W / scalarTriple U V W,
      scalarTriple U V p / scalarTriple U V W],triple_cramer_div U V p W h⟩

/-- A line distinct from two skew lines cannot be coplanar with every
transversal joining points on the skew lines. Testing the four pairs of
endpoints of a tetrahedron suffices. -/
theorem skew_join_avoids_third_line (U V W C Z : Point3) (hvol : scalarTriple U V W ≠ 0)
    (hZ : Z ≠ 0)
    (hleft : ¬ ∃ s k : ℝ, C = s • U ∧ Z = k • U)
    (hright : ¬ ∃ t k : ℝ, C = W + t • V ∧ Z = k • V) :
    ∃ s t : ℝ, scalarTriple (s • U-C) Z (W+t • V-s • U) ≠ 0 := by
  obtain ⟨c,rfl⟩ := exists_axialBasisVector U V W C hvol
  obtain ⟨z,rfl⟩ := exists_axialBasisVector U V W Z hvol
  by_contra! h
  have hpoly (s t : ℝ) :
      -(z 2)*s*t + (z 1 - z 1*c 2 + z 2*c 1)*s +
        (-(z 0)*c 2 + z 2*c 0)*t + z 0*c 1 - z 1*c 0 = 0 := by
    have hleft : s • U - axialBasisVector U V W c =
        axialBasisVector U V W ![s-c 0,-c 1,-c 2] := by
      simp [axialBasisVector,sub_smul,neg_smul]
      abel
    have hright : W+t • V-s • U = axialBasisVector U V W ![-s,t,1] := by
      simp [axialBasisVector,neg_smul]
      abel
    have he := h s t
    rw [hleft,hright,axialBasisVector_triple,mul_eq_zero] at he
    have hz := he.resolve_left hvol
    simp [scalarTriple] at hz
    linear_combination hz
  have h00 := hpoly 0 0
  have h01 := hpoly 0 1
  have h10 := hpoly 1 0
  have h11 := hpoly 1 1
  have hz2 : z 2 = 0 := by linear_combination -h11+h10+h01-h00
  rw [hz2] at h00 h01 h10
  have hz0 : z 0 * c 2 = 0 := by linear_combination h00-h01
  have hz1 : z 1 * (1-c 2) = 0 := by linear_combination h10-h00
  by_cases h0 : z 0 = 0
  · have h1 : z 1 ≠ 0 := by
      intro hz1'
      exact hZ (by simp [axialBasisVector,h0,hz1',hz2])
    have hc2 : c 2 = 1 := by
      have hz := (mul_eq_zero.mp hz1).resolve_left h1
      linarith
    have hc0 : c 0 = 0 := by
      have h' : z 1*c 0 = 0 := by rw [h0] at h00; linear_combination -h00
      exact (mul_eq_zero.mp h').resolve_left h1
    exact hright ⟨c 1,z 1,by simp [axialBasisVector,hc0,hc2,add_comm],
      by simp [axialBasisVector,h0,hz2]⟩
  · have hc2 : c 2 = 0 := (mul_eq_zero.mp hz0).resolve_left h0
    have h1 : z 1 = 0 := by simpa [hc2] using hz1
    have hc1 : c 1 = 0 := by
      have h' : z 0*c 1 = 0 := by rw [h1] at h00; linear_combination h00
      exact (mul_eq_zero.mp h').resolve_left h0
    exact hleft ⟨c 0,z 0,by simp [axialBasisVector,hc1,hc2],
      by simp [axialBasisVector,h1,hz2]⟩

/-- A scalar criterion excluding concurrence of three projected lines.
It is a polynomial, including at axes where the Cramer denominator vanishes. -/
def axialConcurrenceTest (A B C U V Z N : Point3) : ℝ :=
  scalarTriple (A-C) Z N * scalarTriple U V N +
    scalarTriple U Z N * scalarTriple (B-A) V N

theorem axialConcurrenceTest_analytic (A B C U V Z : Point3) :
    AnalyticOnNhd ℝ (axialConcurrenceTest A B C U V Z) univ := by
  intro N _
  exact (((triple_in_axis_analytic (A-C) Z N (mem_univ N)).mul
    (triple_in_axis_analytic U V N (mem_univ N))).add
    ((triple_in_axis_analytic U Z N (mem_univ N)).mul
    (triple_in_axis_analytic (B-A) V N (mem_univ N))))

theorem axialConcurrenceTest_of_coordinates (A B C U V Z N : Point3) (s t h q k : ℝ)
    (h₁ : A+s • U = B+t • V+h • N) (h₂ : A+s • U = C+q • Z+k • N) :
    axialConcurrenceTest A B C U V Z N = 0 := by
  have hw : B-A = s • U-t • V-h • N := by linear_combination (norm := abel) -h₁
  have he : A-C = q • Z+k • N-s • U := by linear_combination (norm := abel) h₂
  unfold axialConcurrenceTest
  rw [hw,he]
  simp only [scalarTriple,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- For distinct supporting lines with a skew pair the concurrence test
is nontrivial. It can therefore be included in a finite list of forbidden
zero sets for a projection direction. -/
theorem axialConcurrenceTest_skew_nonzero (A B C U V Z : Point3)
    (hvol : scalarTriple U V (B-A) ≠ 0) (hZ : Z ≠ 0)
    (hleft : ¬ ∃ s k : ℝ, C-A = s • U ∧ Z = k • U)
    (hright : ¬ ∃ t k : ℝ, C-A = B-A + t • V ∧ Z = k • V) :
    ∃ N : Point3, axialConcurrenceTest A B C U V Z N ≠ 0 := by
  obtain ⟨s,t,h⟩ := skew_join_avoids_third_line U V (B-A) (C-A) Z hvol hZ hleft hright
  let N := (B-A)+t • V-s • U
  have h₁ : scalarTriple U V N = scalarTriple U V (B-A) := by
    simp only [N,scalarTriple,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₂ : scalarTriple (B-A) V N = s*scalarTriple U V (B-A) := by
    simp only [N,scalarTriple,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₃ : scalarTriple (s • U-(C-A)) Z N =
      scalarTriple (A-C) Z N + s*scalarTriple U Z N := by
    simp only [scalarTriple,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨N,?_⟩
  unfold axialConcurrenceTest
  rw [h₁,h₂,show scalarTriple (A-C) Z N * scalarTriple U V (B-A) +
      scalarTriple U Z N * (s*scalarTriple U V (B-A)) =
    (scalarTriple (A-C) Z N + s*scalarTriple U Z N)*scalarTriple U V (B-A) by ring,← h₃]
  exact mul_ne_zero h hvol

end
end KnotRemanence
