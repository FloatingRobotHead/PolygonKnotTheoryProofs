import GlobalDrawingValue
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight Progress
noncomputable section

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

/-- An ordinary polygon deletion carries its original centered closed-knot value
in the same drawing relation used at every subsequent reduction step. -/
def DeletionDrawings {G : Type*} [AddCommGroup G] (v : Curve → G) : Prop :=
  ∀ T : DeletionTest, ∃ X : Node, Nonempty (Encodes X T.diagram) ∧
    DrawingValue v X (extended (fun J => v J - v unknot) T.curve)

/-- A single weight function for all regular vertex deletions. Only realized
full pulls, terminal-value comparison, and initial comparison with polygon
closures enter as geometric hypotheses. -/
theorem polygon_weights_of_drawings {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G)
    (inv : Invariant v) (ord : HasOrder (system d) v) (seed : DeletionDrawings v)
    (desc : DescendingLaw (DrawingValue v)) (supply : ActualMoves) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      BoundedPolygonGaussFormula d (extended (fun J => v J - v unknot)) w := by
  let geo := geometry_of_local_laws desc (drawingValue_backward v inv ord) (drawingValue_pull v inv supply d)
  let w := globalWeight classicalRule d (DrawingValue v)
  refine ⟨w,globalWeight_high _ _ _,?_⟩
  have each (T : DeletionTest) : extended (fun J => v J - v unknot) T.curve = shapeValue w d T.diagram := by
    obtain ⟨X,⟨h⟩,rz⟩ := seed T
    exact formula_of_geometry geo rz T.diagram h
  intro n r hn D rot p hp N j hj t gp reg x B rep
  exact each ⟨n,r,hn,D,rot,p,hp,N,j,hj,t,gp,reg,x,B,rep⟩

theorem manuscript_of_drawings {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (supply : ActualMoves)
    (classify : 1 ≤ d → Invariant v → HasOrder (system d) v →
      DeletionDrawings v ∧ DescendingLaw (DrawingValue v)) : Manuscript4d d v := by
  apply manuscript_of_inputs d v _ Flat.planar_unknot
  intro hd inv ord
  obtain ⟨seed,desc⟩ := classify hd inv ord
  obtain ⟨w,_,formula⟩ := polygon_weights_of_drawings v inv ord seed desc supply
  exact ⟨w,formula⟩

#print axioms drawingValue_backward
#print axioms drawingValue_pull
#print axioms polygon_weights_of_drawings
#print axioms manuscript_of_drawings
end
end KnotRemanence.Oriented.PullValue
