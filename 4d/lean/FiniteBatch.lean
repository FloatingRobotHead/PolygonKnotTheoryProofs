import OrientedPolygonFormula
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.Submodule.EqLocus
namespace KnotRemanence.Oriented.Progress
open Set
noncomputable section

/-- A finite set of rows generates the same integral module as all tests.
The chosen weights need only be available on finite batches. -/
theorem finite_tests_suffice {T V W G : Type*} [AddCommGroup V] [Module ℤ V]
    [IsNoetherian ℤ V] [AddCommGroup G] (row : T → V) (rhs : T → G)
    (evaluation : W → V →ₗ[ℤ] G)
    (finiteFit : ∀ s : Finset T, ∃ w, ∀ t ∈ s, evaluation w (row t) = rhs t) :
    ∃ w, ∀ t, evaluation w (row t) = rhs t := by
  classical
  obtain ⟨b,sub,spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (range row)).mp
    (IsNoetherian.noetherian _)
  choose sample row_sample using fun z : b => sub z.property
  let tests := b.attach.image sample
  obtain ⟨w,hw⟩ := finiteFit tests
  refine ⟨w,fun t => ?_⟩
  obtain ⟨w',hw'⟩ := finiteFit (insert t tests)
  have agree : Submodule.span ℤ (b : Set V) ≤ LinearMap.eqLocus (evaluation w) (evaluation w') := by
    apply Submodule.span_le.mpr
    intro z hz
    let i : b := ⟨z,hz⟩
    have hi : sample i ∈ tests := Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩
    change evaluation w z = evaluation w' z
    rw [← (show row (sample i) = z from row_sample i)]
    exact (hw _ hi).trans (hw' _ (Finset.mem_insert_of_mem hi)).symm
  have member : row t ∈ Submodule.span ℤ (b : Set V) := by
    rw [← spans]
    exact Submodule.subset_span (mem_range_self t)
  exact (show evaluation w (row t) = evaluation w' (row t) from agree member).trans
    (hw' t (Finset.mem_insert_self ..))

abbrev SmallShape (d : ℕ) := {a : ArrowShape // arrowShapeSize a ≤ d}

private instance numberedFinite (n : ℕ) : Finite (NumberedArrowPattern n) :=
  Finite.of_injective (fun a : NumberedArrowPattern n => (a.sign, a.direction, a.before)) (by
    rintro ⟨s,e,b⟩ ⟨s',e',b'⟩ h; simpa using h)

private instance smallFinite (d : ℕ) : Finite (SmallShape d) := by
  let f : (Σ n : Fin (d+1), NumberedArrowPattern n.val) → SmallShape d := fun x =>
    ⟨Quotient.mk arrowPatternSetoid ⟨x.1.val,x.2⟩,show x.1.val ≤ d by omega⟩
  apply Finite.of_surjective f
  rintro ⟨s,hs⟩
  induction s using Quotient.inductionOn with
  | _ p =>
    obtain ⟨n,p⟩ := p
    change n ≤ d at hs
    exact ⟨⟨⟨n,by omega⟩,p⟩,rfl⟩

private noncomputable instance smallFintype (d : ℕ) : Fintype (SmallShape d) := Fintype.ofFinite _
private noncomputable instance smallDecEq (d : ℕ) : DecidableEq (SmallShape d) := Classical.decEq _

/-- Coordinates count occurrences of each unlabelled bounded subdiagram. -/
private def vector (d : ℕ) (a : ArrowShape) : SmallShape d → ℤ :=
  if h : arrowShapeSize a ≤ d then Pi.basisFun ℤ (SmallShape d) ⟨a,h⟩ else 0

def shapeRow {A : Type*} [Fintype A] [DecidableEq A] (d : ℕ) (D : DiagramData A) :
    SmallShape d → ℤ :=
  shapeValue (vector d) d D

def evaluateRow {G : Type*} [AddCommGroup G] (d : ℕ) (w : ArrowShape → G) :
    (SmallShape d → ℤ) →ₗ[ℤ] G :=
  (Pi.basisFun ℤ (SmallShape d)).constr ℤ (fun i => w i.1)

theorem evaluate_shapeRow {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]
    (d : ℕ) (D : DiagramData A) (w : ArrowShape → G) :
    evaluateRow d w (shapeRow d D) = shapeValue w d D := by
  classical
  have entry (a : ArrowShape) (h : arrowShapeSize a ≤ d) : evaluateRow d w (vector d a) = w a := by
    unfold vector
    rw [dite_eq_left h]
    exact (Pi.basisFun ℤ (SmallShape d)).constr_basis ℤ (fun i : SmallShape d => w i.val) ⟨a,h⟩
  unfold shapeRow shapeValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have h := (Finset.mem_filter.mp hs).2
  exact entry _ (by simpa only [SelectedData.arrowShape_size] using h)

/-- One test ranges over exactly the regular configurations used in the oriented
polygon Gauss formula. Its representative and base point are not fixed globally. -/
structure DeletionTest where
  n : ℕ
  r : ℕ
  hn : 5 ≤ n
  D : IndependentDeletion (Fin n) r
  rotation : D.next = finRotate n
  p : ℝ → Fin n → Point3
  continuous : ∀ i, Continuous (fun t => p t i)
  N : Point3
  j : Fin 3
  nonzero : N j ≠ 0
  t : ℝ
  general : VertexGeneralPosition (p t)
  regular : D.RegularGaussSlice p continuous N j nonzero t
  x : Cube r
  diagram : DiagramData (DeletionGaussLabel D)
  represents : (D.gaussMotion p continuous N j nonzero).Represents D.gaussPool t x diagram

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

def DeletionTest.curve (T : DeletionTest) := deletionCurve T.hn T.D (T.p T.t) T.x

def FiniteBatchFormula {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  ∀ s : Finset DeletionTest, ∃ w : ArrowShape → G,
    ∀ T ∈ s, v T.curve = shapeValue w d T.diagram

set_option maxHeartbeats 1600000 in
theorem finite_batch_iff_global {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) :
    FiniteBatchFormula d v ↔ ∃ w, BoundedPolygonGaussFormula d v w := by
  constructor
  · intro batch
    obtain ⟨w,hw⟩ := finite_tests_suffice (fun T : DeletionTest => shapeRow d T.diagram)
      (fun T => v T.curve) (evaluateRow d) (by
        intro s
        obtain ⟨w,hw⟩ := batch s
        exact ⟨w,fun T hT => (evaluate_shapeRow d T.diagram w).trans (hw T hT).symm⟩)
    have each (T : DeletionTest) : v T.curve = shapeValue w d T.diagram :=
      (hw T).symm.trans (evaluate_shapeRow d T.diagram w)
    refine ⟨w,?_⟩
    intro n r hn D rot p hp N j hj t gp reg x B rep
    let T : DeletionTest := ⟨n,r,hn,D,rot,p,hp,N,j,hj,t,gp,reg,x,B,rep⟩
    exact each T
  · rintro ⟨w,hw⟩ s
    exact ⟨w,fun T _ => hw T.hn T.D T.rotation T.p T.continuous T.N T.j T.nonzero T.t
      T.general T.regular T.x T.diagram T.represents⟩

/-- The complete manuscript endpoint follows from finite-batch GPV existence. -/
theorem manuscript_of_finite_batches {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (batches : 1 ≤ d → Invariant v → HasOrder (system d) v →
      FiniteBatchFormula d (extended (fun K => v K - v unknot))) : Manuscript4d d v :=
  manuscript_of_inputs d v (fun hd hv ft => (finite_batch_iff_global _ _).mp (batches hd hv ft))
    Flat.planar_unknot

#print axioms finite_batch_iff_global
#print axioms manuscript_of_finite_batches

end
end KnotRemanence.Oriented.Progress
