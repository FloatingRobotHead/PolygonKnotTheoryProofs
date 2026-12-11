import RoundedClosedVisits
import RoundedDeletionType
namespace KnotRemanence.Oriented.PullValue
open PolygonRounding Progress
noncomputable section
/-- Every regular vertex deletion has an ordinary smooth periodic representative in
Euclidean three-space. Its complete signed diagram and its oriented knot type
belong to the same representative. -/
theorem closed_deletion_model (T : DeletionTest) :
    Nonempty (ClosedVisitModel T.diagram T.curve) := by
  obtain ⟨a,D,rep⟩ := T.regular.realizes_long_diagram T.D T.hn T.rotation T.p T.continuous
    T.N T.j T.nonzero T.t T.general T.x T.diagram T.represents
  obtain ⟨M⟩ := regular_deletion_rounding T.D T.hn T.rotation T.p T.continuous
    T.N T.j T.nonzero T.t T.general T.regular T.x a D
  exact model_of_rounded_cut D (T.regular.deletion_projection T.D T.hn T.rotation T.p T.continuous
    T.N T.j T.nonzero T.t T.x) T.nonzero M rep (rounded_deletion_type T a D M)

#print axioms closed_deletion_model
end
end KnotRemanence.Oriented.PullValue
