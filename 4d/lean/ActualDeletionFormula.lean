import ClosedDeletionModels
import ClosedDrawingAdapter
import ManuscriptFromDrawings
import CornerRelabeling
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight Progress
noncomputable section
noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

theorem deletion_drawings {G : Type*} [AddCommGroup G] (v : Curve → G) (inv : Invariant v) :
    DeletionDrawings v := by
  intro T
  obtain ⟨M⟩ := closed_deletion_model T
  obtain ⟨X,⟨E⟩⟩ := encodes_realized T.diagram (chosenSmooth T).diagram
  exact ⟨X,⟨E⟩,closed_model_drawing v inv M E⟩

/-- A full pull preserves each ordinary resolution up to oriented knot type.
The source clock and ambient motion can be different at different resolutions. -/
def ResolutionPulls : Prop :=
  ∀ (X : Node) (D : Drawing X.1.val X.2) (a c : ℕ) (e : Bool)
    (ha : a ∈ X.1.val.arrows) (hc : c ∈ X.1.val.chordLabels)
    (hb : X.1.val.pos (a,e) < X.1.val.pos (c,false))
    (hi : ∀ i, X.1.val.Active i → ∀ f, ¬(X.1.val.pos (a,e)<X.1.val.pos (i,f) ∧
      X.1.val.pos (i,f)<X.1.val.pos (c,false))),
    (∀ n, X.1.val.BadPosition n → X.1.val.pos (c,false) ≤ n) →
    let Y := fullPull classicalRule X ha hc hb hi
    ∃ E : Drawing Y.1.val Y.2, ∀ p, SameOrientedType (D.corner p) (E.corner p)

/-- Terminal classification stated only in terms of knots at individual resolutions,
allowing arbitrary bijections between the two sets of signed chord labels. -/
def TerminalResolutionMatches : Prop :=
  ∀ (X Y : Node) (D : Drawing X.1.val X.2) (E : Drawing Y.1.val Y.2),
    X.1.val.Terminal → Y.1.val.Terminal → bare X = bare Y →
    ∃ e : X.1.val.chordLabels ≃ Y.1.val.chordLabels,
      ∀ p q, (∀ i, p i.val = q (e i).val) → SameOrientedType (D.corner p) (E.corner q)

theorem descending_of_resolution_matches {G : Type*} [AddCommGroup G] (v : Curve → G)
    (inv : Invariant v) (h : TerminalResolutionMatches) : DescendingLaw (DrawingValue v) := by
  rintro X Y _ _ ⟨D,rfl⟩ ⟨E,rfl⟩ hX hY eq
  obtain ⟨e,matchCorners⟩ := h X Y D E hX hY eq
  exact value_of_corner_relabel v inv X.1.property Y.1.property D E e matchCorners

theorem pull_of_resolutions {G : Type*} [AddCommGroup G] (v : Curve → G)
    (inv : Invariant v) (supply : ResolutionPulls) (d : ℕ) : PullLaw (DrawingValue v) classicalRule d := by
  rintro X _ ⟨D,rfl⟩ _ a c e ha hc hb hi first
  let Y := fullPull classicalRule X ha hc hb hi
  obtain ⟨E,corners⟩ := supply X D a c e ha hc hb hi first
  refine ⟨E,?_⟩
  unfold value
  rw [wordValue_named Y.1.val Y.1.property,wordValue_named X.1.val X.1.property]
  apply congrArg (signedSum _)
  funext p
  exact (extended_same _ (fun K J hK eq => congrArg (fun z => z-v unknot) (inv K J hK eq)) (corners p)).symm

theorem resolutionPulls_of_actual (supply : ActualMoves) : ResolutionPulls := by
  rintro ⟨W,sg⟩ D a c e ha hc hb hi first
  obtain ⟨B,box⟩ := supply ⟨W,sg,D⟩ (.chord a c e ha hc hb hi first)
  exact ⟨B,fun p => same_of_ambient (chart_corners box.resolutions p)⟩

/-- The same weight is used on every polygon deletion. Both remaining
hypotheses are statements about ordinary knot types and drawings, independent
of the degree, the invariant, and its coefficient group. -/
theorem actual_polygon_weights {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G)
    (inv : Invariant v) (ord : HasOrder (system d) v) (pull : ResolutionPulls)
    (desc : TerminalResolutionMatches) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      BoundedPolygonGaussFormula d (extended (fun J => v J-v unknot)) w := by
  let geo := geometry_of_local_laws (descending_of_resolution_matches v inv desc)
    (drawingValue_backward v inv ord) (pull_of_resolutions v inv pull d)
  refine ⟨globalWeight classicalRule d (DrawingValue v),globalWeight_high _ _ _,?_⟩
  have each (T : DeletionTest) : extended (fun J => v J-v unknot) T.curve =
      shapeValue (globalWeight classicalRule d (DrawingValue v)) d T.diagram := by
    obtain ⟨X,⟨E⟩,h⟩ := deletion_drawings v inv T
    exact formula_of_geometry geo h T.diagram E
  intro n r hn D rot p hp N j hj t gp reg x B rep
  exact each ⟨n,r,hn,D,rot,p,hp,N,j,hj,t,gp,reg,x,B,rep⟩

theorem manuscript_of_resolution_geometry {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (pull : ResolutionPulls) (desc : TerminalResolutionMatches) : Manuscript4d d v := by
  apply manuscript_of_inputs d v _ Flat.planar_unknot
  intro _ inv ord
  obtain ⟨w,_,formula⟩ := actual_polygon_weights v inv ord pull desc
  exact ⟨w,formula⟩

#print axioms deletion_drawings
#print axioms actual_polygon_weights
#print axioms manuscript_of_resolution_geometry
end
end KnotRemanence.Oriented.PullValue
