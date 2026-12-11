import WeightAssembly
import RealizedEncoding
import SmoothPolygonEndpoint
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit
open scoped ContDiff
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- One weight on the project's original unlabelled ordinary arrow shapes.
Invalid Boolean matrices and shapes above the degree receive zero. -/
def globalWeight (rule : Rule) (d : ℕ) (real : Node → G → Prop) (k : ArrowShape) : G := by
  classical
  exact if arrowShapeSize k ≤ d then
      if h : ∃ X, HasPattern X k then classWeight rule d (terminalValue real) (cls (Classical.choose h)) else 0
    else 0

theorem globalWeight_high (rule : Rule) (d : ℕ) (real : Node → G → Prop) (k : ArrowShape)
    (hi : d < arrowShapeSize k) : globalWeight rule d real k = 0 := by simp [globalWeight,not_le.mpr hi]

theorem globalWeight_low (rule : Rule) (d : ℕ) (real : Node → G → Prop)
    {k : ArrowShape} {X : Node} (hk : arrowShapeSize k ≤ d) (pres : HasPattern X k) :
    globalWeight rule d real k = classWeight rule d (terminalValue real) (cls X) := by
  classical
  have h : ∃ X, HasPattern X k := ⟨X,pres⟩
  simp only [globalWeight,hk,ite_true,dite_eq_left h]
  exact congrArg _ (same_pattern (Classical.choose_spec h) pres)

/-- Geometric terminal classification and geometric value-preserving moves
suffice for a single bounded weight over *all* ordinary encoded inputs, all
numbers of crossings and all enumerations. -/
theorem formula_of_geometry {A : Type*} [Fintype A] [DecidableEq A]
    {rule : Rule} {d : ℕ} {real : Node → G → Prop} (geo : Geometry real rule d)
    {X : Node} {z : G} (rz : real X z) (B : DiagramData A) (h : Encodes X B) :
    z = shapeValue (globalWeight rule d real) d B := by
  classical
  let F := classWeight rule d (terminalValue real)
  let tval := fun s : Finset A => F (cls (keep X (s.image h.label)))
  have cap : X.1.1.chordLabels.card ≤ d := by simp [h.pure]
  rw [value_eq_expansion geo X z rz cap]
  unfold expand
  rw [h.arrows,powerset_image,sum_image (image_injOn_powerset_of_injOn h.label.injective.injOn)]
  change ∑ s ∈ B.activeArrows.powerset, tval s = _
  have cut : ∀ s ∈ B.activeArrows.powerset, ¬ s.card ≤ d → tval s = 0 := by
    intro s hs above
    unfold tval F
    rw [classWeight_eq]
    apply raw_high
    · exact cap
    · simpa [h.kept_degree s (mem_powerset.mp hs)] using Nat.lt_of_not_ge above
  rw [← Finset.sum_filter_of_ne (p := fun s : Finset A => s.card ≤ d)]
  · apply sum_congr rfl
    intro s hs
    obtain ⟨sub,low⟩ := mem_filter.mp hs
    exact (globalWeight_low rule d real (by simpa only [SelectedData.arrowShape_size] using low)
      (h.kept_has_pattern s (mem_powerset.mp sub))).symm
  · intro s hs nz; exact of_not_not (fun above => nz (cut s hs above))

/-- Ordinary geometric input. The complete smooth long diagram is an actual
embedding with a regular projection and the over/under data supplied by the
original project. This clause supplies the initial word automatically. -/
def SmoothSeed (value : (ℝ → PullSpace) → G) (X : Node) (z : G) : Prop :=
  ∃ (A : Type) (fin : Fintype A) (dec : DecidableEq A) (B : DiagramData A) (f : ℝ → PullSpace),
    ContDiff ℝ ∞ f ∧ (∀ t, deriv (pullProjection ∘ f) t ≠ 0) ∧ RealizesLongDiagram f B ∧
    Nonempty (@Encodes A fin dec X B) ∧ value f = z

/-- Add the values on singular geometric drawings to the ordinary roots. -/
def WithSmooth (value : (ℝ → PullSpace) → G) (singular : Node → G → Prop) (X : Node) (z : G) :=
  SmoothSeed value X z ∨ singular X z

theorem smooth_uniform_weights (value : (ℝ → PullSpace) → G) (d : ℕ) (rule : Rule)
    (singular : Node → G → Prop) (geo : Geometry (WithSmooth value singular) rule d) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      ∀ {A : Type} [Fintype A] [DecidableEq A] (f : ℝ → PullSpace) (B : DiagramData A),
        ContDiff ℝ ∞ f → (∀ t, deriv (pullProjection ∘ f) t ≠ 0) →
        RealizesLongDiagram f B → value f = shapeValue w d B := by
  refine ⟨globalWeight rule d (WithSmooth value singular),globalWeight_high rule d (WithSmooth value singular),?_⟩
  intro A fin dec f B smooth reg rep
  obtain ⟨X,⟨h⟩⟩ := encodes_realized B rep
  apply formula_of_geometry geo (X := X) _ B h
  exact Or.inl ⟨A,fin,dec,B,f,smooth,reg,rep,⟨h⟩,rfl⟩

end
end KnotRemanence.GPVPositionedWord.Weight

namespace KnotRemanence.Oriented.Progress
open GPVPositionedWord.Weight
noncomputable section
/-- The original single-knot manuscript theorem through oriented closure,
cut smoothing, descending classification and the local geometric reducer.
No global or finite-batch formula occurs in its inputs. -/
theorem manuscript_of_local_geometry {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (round : ∀ T, Nonempty (SmoothRepresentative T))
    (geo : 1 ≤ d → Invariant v → HasOrder (system d) v →
      ∃ (value : (ℝ → PullSpace) → G) (rule : Rule) (singular : Node → G → Prop),
        (∀ T (M : SmoothRepresentative T), value M.f = extended (fun K => v K - v unknot) T.curve) ∧
        Geometry (WithSmooth value singular) rule d) :
    Manuscript4d d v := by
  apply manuscript_of_smooth_polygon_batches d v round
  intro hd hv ft
  obtain ⟨value,rule,singular,close,g⟩ := geo hd hv ft
  obtain ⟨w,_,formula⟩ := smooth_uniform_weights value d rule singular g
  refine ⟨value,close,fun batch models => ⟨w,fun T ht => ?_⟩⟩
  let M := models T ht
  exact @formula _ (Fintype.ofFinite _) _ M.f T.diagram M.smooth M.regular M.diagram

#print axioms manuscript_of_local_geometry
#print axioms KnotRemanence.GPVPositionedWord.Weight.smooth_uniform_weights
end
end KnotRemanence.Oriented.Progress
