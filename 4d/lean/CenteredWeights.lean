import Chunk8Endpoint
namespace KnotRemanence.Oriented.Progress
open GPVPositionedWord.Weight
open scoped ContDiff
noncomputable section

/-- Every compatible oriented closure contributes its original centered value.
Using a relation here avoids choosing an invariant on all maps of the long line. -/
def ClosedSeed {G : Type*} [AddCommGroup G] (v : Curve → G) (X : Node) (z : G) : Prop :=
  ∃ (A : Type) (fin : Fintype A) (dec : DecidableEq A) (B : DiagramData A)
    (f : ℝ → PullSpace) (K : Curve), ContDiff ℝ ∞ f ∧
    (∀ t, deriv (pullProjection ∘ f) t ≠ 0) ∧ RealizesLongDiagram f B ∧ ClosesTo f K ∧
    Nonempty (@Encodes A fin dec X B) ∧ extended (fun J => v J - v unknot) K = z

def WithClosures {G : Type*} [AddCommGroup G] (v : Curve → G) (singular : Node → G → Prop)
    (X : Node) (z : G) : Prop := ClosedSeed v X z ∨ singular X z

/-- The quantifier for the weight precedes every drawing, enumeration and
compatible oriented closure. The right hand side is the original shape sum. -/
theorem centered_smooth_diagrams {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (rule : Rule) (singular : Node → G → Prop)
    (desc : DescendingLaw (WithClosures v singular)) (back : BackwardLaw (WithClosures v singular) d)
    (pull : PullLaw (WithClosures v singular) rule d) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      ∀ {A : Type} [Fintype A] [DecidableEq A] (f : ℝ → PullSpace) (B : DiagramData A) (K : Curve),
        ContDiff ℝ ∞ f → (∀ t, deriv (pullProjection ∘ f) t ≠ 0) → RealizesLongDiagram f B →
        ClosesTo f K → extended (fun J => v J - v unknot) K = shapeValue w d B := by
  let geo := geometry_of_local_laws desc back pull
  refine ⟨globalWeight rule d (WithClosures v singular),globalWeight_high rule d _,?_⟩
  intro A fin dec f B K smooth reg rep close
  obtain ⟨X,⟨h⟩⟩ := encodes_realized B rep
  apply formula_of_geometry geo (X := X) _ B h
  exact Or.inl ⟨A,fin,dec,B,f,K,smooth,reg,rep,close,⟨h⟩,rfl⟩

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

theorem centered_deletion_diagrams {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (rule : Rule) (singular : Node → G → Prop)
    (desc : DescendingLaw (WithClosures v singular)) (back : BackwardLaw (WithClosures v singular) d)
    (pull : PullLaw (WithClosures v singular) rule d) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      BoundedPolygonGaussFormula d (extended (fun J => v J - v unknot)) w := by
  obtain ⟨w,high,formula⟩ := centered_smooth_diagrams d v rule singular desc back pull
  have each (T : DeletionTest) : extended (fun J => v J - v unknot) T.curve = shapeValue w d T.diagram :=
    @formula _ (Fintype.ofFinite _) _ (chosenSmooth T).f T.diagram T.curve
      (chosenSmooth T).smooth (chosenSmooth T).regular (chosenSmooth T).diagram (chosenSmooth T).closure
  refine ⟨w,high,?_⟩
  intro n r hn D rot p hp N j hj t gp reg x B rep
  exact each ⟨n,r,hn,D,rot,p,hp,N,j,hj,t,gp,reg,x,B,rep⟩

/-- The geometry supplying these laws must use the actual centered values of
compatible closures. No globally defined long evaluation or comparison between
two candidate long evaluations is an additional premise. -/
theorem manuscript_of_centered_moves {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (geometry : 1 ≤ d → Invariant v → HasOrder (system d) v →
      ∃ (rule : Rule) (singular : Node → G → Prop), DescendingLaw (WithClosures v singular) ∧
        BackwardLaw (WithClosures v singular) d ∧ PullLaw (WithClosures v singular) rule d) :
    Manuscript4d d v := by
  apply manuscript_of_inputs d v _ Flat.planar_unknot
  intro hd inv order
  obtain ⟨rule,singular,desc,back,pull⟩ := geometry hd inv order
  obtain ⟨w,_,formula⟩ := centered_deletion_diagrams d v rule singular desc back pull
  exact ⟨w,formula⟩

#print axioms centered_smooth_diagrams
#print axioms centered_deletion_diagrams
#print axioms manuscript_of_centered_moves
end
end KnotRemanence.Oriented.Progress
