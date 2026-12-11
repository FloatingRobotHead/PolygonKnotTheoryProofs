import TrexagonCompat
import PhysicalSpectatorSubsets

namespace Trefoil.SpectatorEdit
open Set Filter Metric Topology OneHole OneHole.Extraction Tangle
open scoped Topology
noncomputable section

namespace BallModel

noncomputable def resolution (D : BallModel) (u : Bool) : Bool × Time → Space :=
  if u then D.after else D.before

theorem resolution_embedding (D : BallModel) (u : Bool) :
    IsEmbedding (D.resolution u) := by
  cases u <;> simp only [resolution, Bool.false_eq_true, if_false, if_true]
  · exact D.beforeEmb
  · exact D.afterEmb

theorem resolution_endpoints (D : BallModel) (u v e : Bool) (t : Time)
    (ht : t = 0 ∨ t = 1) : D.resolution v (e,t) = D.resolution u (e,t) := by
  cases u <;> cases v <;> simp only [resolution, Bool.false_eq_true, if_false, if_true]
  · exact D.ends e t ht
  · exact (D.ends e t ht).symm

theorem resolution_boundary (D : BallModel) (u e : Bool) (t : Time)
    (ht : t = 0 ∨ t = 1) : D.resolution u (e,t) ∈ sphere D.center D.radius := by
  rw [D.resolution_endpoints false u e t ht]
  exact D.boundary e t ht

theorem resolution_interior (D : BallModel) (u e : Bool) (t : Time)
    (h0 : t ≠ 0) (h1 : t ≠ 1) : D.resolution u (e,t) ∈ ball D.center D.radius := by
  cases u
  · exact (D.interior e t h0 h1).1
  · exact (D.interior e t h0 h1).2

noncomputable def between (D : BallModel) (u v : Bool) : BallModel where
  center := D.center
  radius := D.radius
  positive := D.positive
  before := D.resolution u
  after := D.resolution v
  beforeEmb := D.resolution_embedding u
  afterEmb := D.resolution_embedding v
  ends := D.resolution_endpoints u v
  boundary := D.resolution_boundary u
  interior e t h0 h1 := ⟨D.resolution_interior u e t h0 h1,
    D.resolution_interior v e t h0 h1⟩

end BallModel

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

noncomputable def resolutionTrace (D : ι → BallModel) (u : ι → Bool) : ι × Bool × Time → Space :=
  fun d => (D d.1).resolution (u d.1) d.2

noncomputable def resolutionKnot (D : ι → BallModel) (T : Set Space) (u : ι → Bool) : Set Space :=
  (T \ ⋃ j, ball (D j).center (D j).radius) ∪ range (resolutionTrace D u)

noncomputable def of_resolutions (D : ι → BallModel)
    (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
      (closedBall (D k).center (D k).radius))) (u v : ι → Bool) : Edits ι :=
  of_ball_models (fun j => (D j).between (u j) (v j)) apart

theorem resolutions_replace_trace (D : ι → BallModel)
    (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
      (closedBall (D k).center (D k).radius))) (u v : ι → Bool) (d : ι × Bool × Time) :
    (of_resolutions D apart u v).replace (resolutionTrace D u d) = resolutionTrace D v d :=
  (of_resolutions D apart u v).on_old d

theorem resolutions_editedKnot (D : ι → BallModel)
    (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
      (closedBall (D k).center (D k).radius))) (u v : ι → Bool) (T : Set Space) :
    (of_resolutions D apart u v).editedKnot T = resolutionKnot D T v := rfl

omit [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι] in

theorem resolutionKnot_eq_of_traces (D : ι → BallModel) (T : Set Space) (u : ι → Bool)
    (trace : ∀ j, T ∩ closedBall (D j).center (D j).radius =
      range ((D j).resolution (u j))) : resolutionKnot D T u = T := by
  ext x
  constructor
  · rintro (⟨hx,_⟩ | ⟨⟨j,e,t⟩,rfl⟩)
    · exact hx
    · have h : (D j).resolution (u j) (e,t) ∈ T ∩ closedBall (D j).center (D j).radius := by
        rw [trace j]
        exact mem_range_self (e,t)
      exact h.1
  · intro hx
    by_cases h : x ∈ ⋃ j, ball (D j).center (D j).radius
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      have ht : x ∈ T ∩ closedBall (D j).center (D j).radius := ⟨hx,ball_subset_closedBall hj⟩
      rw [trace j] at ht
      obtain ⟨⟨e,t⟩,rfl⟩ := ht
      exact Or.inr ⟨(j,e,t),rfl⟩
    · exact Or.inl ⟨hx,h⟩

theorem resolutions_image (D : ι → BallModel)
    (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
      (closedBall (D k).center (D k).radius))) (u v : ι → Bool) (T : Set Space) :
    (of_resolutions D apart u v).replace '' resolutionKnot D T u = resolutionKnot D T v := by
  let P := of_resolutions D apart u v
  have fixed : P.replace '' (T \ P.rooms) = T \ P.rooms := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [P.fixed hy.2]
    · intro hx
      exact ⟨x,hx,P.fixed hx.2⟩
  change P.replace '' ((T \ P.rooms) ∪ range P.old) = (T \ P.rooms) ∪ range P.newPath
  rw [image_union, fixed, ← range_comp]
  congr 1
  apply congrArg range
  funext d
  exact P.on_old d

theorem all_protected_resolutions_split {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (D : ι → BallModel)
      (apart : Pairwise (fun j k => Disjoint (closedBall (D j).center (D j).radius)
        (closedBall (D k).center (D k).radius))) (u : ι → Bool) (e : Bool)
      {a l r b : ℝ} {G : GoodCut K}
      (_ : PrivateCut K a l r b G) (_ : ¬HasTrefoilHexagon K) {B C : Set Space},
      IsCompact B → IsCompact C →
      Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C) →
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C →
      ∀ H : Space ≃ₜ Space, H '' closedArc K a l = range (M.smoothingCircle s e) →
      H '' closedArc K r b = range (M.smoothingCircle s (!e)) →
      (∀ j, MapsTo H.symm (ball (D j).center (D j).radius) B ∨
        MapsTo H.symm (ball (D j).center (D j).radius) C) →
      (∀ j, E.D.family s ∩ closedBall (D j).center (D j).radius =
        range ((D j).resolution (u j))) →
      (∀ j, Disjoint (ball (D j).center (D j).radius)
        (range (M.box s ∘ chordBand (M.height s)))) →
      ∀ v : ι → Bool,
      let P := of_resolutions D apart u v
      let f := fun k : Bool => P.replace ∘ M.smoothingCircle s k
      (∀ k, IsEmbedding (f k)) ∧
        bandSmoothing (M.box s ∘ chordBand (M.height s)) (resolutionKnot D (E.D.family s) v) =
          range (f e) ∪ range (f (!e)) ∧ SphereSeparated (range (f e)) (range (f (!e))) := by
  filter_upwards [physical_smoothing_split_after_protected_edits (ι:=ι) M] with s applyEdits
  intro D apart u e a l r b G cut noHex B C bC cC early late H left right rooms trace inactive v
  let P := of_resolutions D apart u v
  have slice : AtSlice M s P := AtSlice.of_room_traces P trace inactive
  exact applyEdits P e cut noHex bC cC early late H left right rooms slice

end
end Trefoil.SpectatorEdit
