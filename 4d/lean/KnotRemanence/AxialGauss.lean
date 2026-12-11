module

public import KnotRemanence.CrossingCoordinates
public import KnotRemanence.AnalyticDensity

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

/-- Projection along N in a fixed coordinate chart on the quotient plane. -/
def axialProject (N : Point3) (j : Fin 3) (p : Point3) : Point3 :=
  p - (p j / N j) • N

theorem axialProject_continuous (N : Point3) (j : Fin 3) :
    Continuous (axialProject N j) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : Point3 => p i - (p j / N j) * N i)
  have hc (k : Fin 3) : Continuous (fun p : Point3 => p k) := continuous_apply k
  exact (hc i).sub (((hc j).div_const (N j)).mul_const (N i))

theorem axialProject_eq_iff (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (p q : Point3) :
    axialProject N j p = axialProject N j q ↔ ∃ h : ℝ, p = q + h • N := by
  constructor
  · intro he
    refine ⟨p j / N j - q j / N j, ?_⟩
    change p - (p j / N j) • N = q - (q j / N j) • N at he
    rw [sub_smul]
    linear_combination (norm := abel) he
  · rintro ⟨h, rfl⟩
    unfold axialProject
    change q + h • N - ((q j + h * N j) / N j) • N = q - (q j / N j) • N
    rw [add_div,mul_div_cancel_right₀ _ hj,add_smul]
    abel

def edgePoint (A B : Point3) (s : ℝ) : Point3 := A + s • (B - A)

/-- Ordered crossing parameters: first edge, second edge, and the signed
height of the first branch above the second along the axial direction. -/
def AxialCross.determinant (N A B C D : Point3) : ℝ :=
  scalarTriple (B-A) (D-C) N

def AxialCross.first (N A B C D : Point3) : ℝ :=
  scalarTriple (C-A) (D-C) N / AxialCross.determinant N A B C D

def AxialCross.second (N A B C D : Point3) : ℝ :=
  -(scalarTriple (B-A) (C-A) N / AxialCross.determinant N A B C D)

def AxialCross.height (N A B C D : Point3) : ℝ :=
  -(scalarTriple (B-A) (D-C) (C-A) / AxialCross.determinant N A B C D)

theorem AxialCross.height_mul_det (N A B C D : Point3)
    (hδ : AxialCross.determinant N A B C D ≠ 0) :
    AxialCross.height N A B C D * AxialCross.determinant N A B C D =
      scalarTriple (B-A) (C-A) (D-A) := by
  unfold AxialCross.height
  rw [neg_mul,div_mul_cancel₀ _ hδ,crossing_height_volume,neg_neg]

theorem AxialCross.coordinates (N A B C D : Point3)
    (hδ : AxialCross.determinant N A B C D ≠ 0) :
    edgePoint A B (AxialCross.first N A B C D) =
      edgePoint C D (AxialCross.second N A B C D) + AxialCross.height N A B C D • N := by
  have h := triple_cramer_div (B-A) (D-C) (C-A) N hδ
  unfold edgePoint AxialCross.first AxialCross.second AxialCross.height AxialCross.determinant
  rw [neg_smul,neg_smul]
  linear_combination (norm := abel) -h

theorem AxialCross.coordinates_iff (N A B C D : Point3)
    (hδ : AxialCross.determinant N A B C D ≠ 0) (s t h : ℝ) :
    edgePoint A B s = edgePoint C D t + h • N ↔
      s = AxialCross.first N A B C D ∧ t = AxialCross.second N A B C D ∧
        h = AxialCross.height N A B C D := by
  constructor
  · intro he
    exact projected_crossing_coordinates_unique A B C D N hδ _ _ _ _ _ _ he
      (AxialCross.coordinates N A B C D hδ)
  · rintro ⟨rfl,rfl,rfl⟩
    exact AxialCross.coordinates N A B C D hδ

theorem AxialCross.projected_intersection_iff (N A B C D : Point3) (j : Fin 3)
    (hj : N j ≠ 0) (hδ : AxialCross.determinant N A B C D ≠ 0) (s t : ℝ) :
    axialProject N j (edgePoint A B s) = axialProject N j (edgePoint C D t) ↔
      s = AxialCross.first N A B C D ∧ t = AxialCross.second N A B C D := by
  rw [axialProject_eq_iff _ _ hj]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨((AxialCross.coordinates_iff N A B C D hδ s t h).mp he).1,
      ((AxialCross.coordinates_iff N A B C D hδ s t h).mp he).2.1⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,AxialCross.coordinates N A B C D hδ⟩

theorem analyticAt_scalarTriple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {u v w : E → Point3} (hu : ∀ i, AnalyticAt ℝ (fun t => u t i) x)
    (hv : ∀ i, AnalyticAt ℝ (fun t => v t i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun t => w t i) x) :
    AnalyticAt ℝ (fun t => scalarTriple (u t) (v t) (w t)) x := by
  exact (((hu 0).mul (((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1)))).sub
    ((hu 1).mul (((hv 0).mul (hw 2)).sub ((hv 2).mul (hw 0))))).add
    ((hu 2).mul (((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))))

theorem triple_in_axis_analytic (u v : Point3) :
    AnalyticOnNhd ℝ (scalarTriple u v) univ := by
  intro N _
  exact analyticAt_scalarTriple N (fun _ => analyticAt_const) (fun _ => analyticAt_const)
    (fun i => (ContinuousLinearMap.proj i : Point3 →L[ℝ] ℝ).analyticAt N)

theorem exists_common_analytic_axis {E : Type*} [Fintype E] (f : E → Point3 → ℝ)
    (hf : ∀ e, AnalyticOnNhd ℝ (f e) univ) (hne : ∀ e, ∃ N, f e N ≠ 0) :
    ∃ N : Point3, N ≠ 0 ∧ ∀ e, f e N ≠ 0 := by
  classical
  let U (e : E) : Set Point3 := {N | f e N ≠ 0}
  have hO (e : E) : IsOpen (U e) := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun N => (hf e N (mem_univ N)).continuousAt)
  have hD (e : E) : Dense (U e) := by
    obtain ⟨N,hN⟩ := hne e
    exact analytic_nonzero_dense _ (hf e) N hN
  have h := (finite_open_dense_intersection Finset.univ U hO hD).2
  obtain ⟨N,hN,hs⟩ := h.inter_open_nonempty ({0} : Set Point3)ᶜ
    (isClosed_singleton.isOpen_compl) ⟨1,by simp⟩
  exact ⟨N,by simpa using hN,fun e => hs e (Finset.mem_univ e)⟩

end
end KnotRemanence
