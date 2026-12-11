import LocalValueLaws
import ExactSmoothRepresentative
namespace KnotRemanence.Oriented.Progress
open GPVPositionedWord.Weight
noncomputable section

/-- The exact smoothing theorem supplies a single model with the right closure
and every original crossing. -/
def chosenSmooth (T : DeletionTest) : SmoothRepresentative T :=
  Classical.choice (smooth_representative T)

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

/-- Construct the same bounded weight across the entire family of deletion tests. -/
theorem polygon_formula_of_local_laws {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (value : (ℝ → PullSpace) → G) (rule : Rule) (singular : Node → G → Prop)
    (close : ∀ T, value (chosenSmooth T).f = extended (fun J => v J - v unknot) T.curve)
    (desc : DescendingLaw (WithSmooth value singular))
    (back : BackwardLaw (WithSmooth value singular) d)
    (pull : PullLaw (WithSmooth value singular) rule d) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      BoundedPolygonGaussFormula d (extended (fun J => v J - v unknot)) w := by
  obtain ⟨w,high,formula⟩ := smooth_uniform_weights value d rule singular
    (geometry_of_local_laws desc back pull)
  have each (T : DeletionTest) : extended (fun J => v J - v unknot) T.curve = shapeValue w d T.diagram :=
    (close T).symm.trans (@formula _ (Fintype.ofFinite _) _ (chosenSmooth T).f T.diagram
      (chosenSmooth T).smooth (chosenSmooth T).regular (chosenSmooth T).diagram)
  refine ⟨w,high,?_⟩
  intro n r hn D rot p hp N j hj t gp reg x B rep
  exact each ⟨n,r,hn,D,rot,p,hp,N,j,hj,t,gp,reg,x,B,rep⟩

/-- Only local geometric laws and the closure value of the selected smooth
models remain as external inputs to this implication. Its conclusion is the
original project's manuscript statement. -/
theorem manuscript_after_chunk8 {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (geometry : 1 ≤ d → Invariant v → HasOrder (system d) v →
      ∃ (value : (ℝ → PullSpace) → G) (rule : Rule) (singular : Node → G → Prop),
        (∀ T, value (chosenSmooth T).f = extended (fun J => v J - v unknot) T.curve) ∧
        DescendingLaw (WithSmooth value singular) ∧ BackwardLaw (WithSmooth value singular) d ∧
        PullLaw (WithSmooth value singular) rule d) :
    Manuscript4d d v := by
  apply manuscript_of_inputs d v _ Flat.planar_unknot
  intro hd inv order
  obtain ⟨value,rule,singular,close,desc,back,pull⟩ := geometry hd inv order
  obtain ⟨w,_,formula⟩ := polygon_formula_of_local_laws d v value rule singular close desc back pull
  exact ⟨w,formula⟩

#print axioms polygon_formula_of_local_laws
#print axioms manuscript_after_chunk8
end
end KnotRemanence.Oriented.Progress
