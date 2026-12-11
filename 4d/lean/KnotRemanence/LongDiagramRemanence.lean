module
public import KnotRemanence.PolygonResolutionRealization
public import KnotRemanence.AnalyticKnotRemanence
@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- An encoded diagram of a long embedding. The two branches of each
crossing retain their raw names, and their order is measured on the line. -/
def RealizesLongDiagram {A : Type*} (f : ℝ → PullSpace) (B : DiagramData A) : Prop :=
  IsEmbedding f ∧ (∃ R : ℝ, ∀ s, R ≤ |s| → f s = pullPoint s 0 0) ∧
  ∃ τ : ({b : A // B.present b = true} × Bool) → ℝ,
    Function.Injective τ ∧
    (∀ u v, B.before (u.1.val,u.2) (v.1.val,v.2) = true ↔ τ u < τ v) ∧
    (∀ b, pullProjection (f (τ (b,false))) = pullProjection (f (τ (b,true)))) ∧
    (∀ b, ∃ u v : ProjectionPlane,
      HasDerivAt (fun z => pullProjection (f z)) u (τ (b,false)) ∧
      HasDerivAt (fun z => pullProjection (f z)) v (τ (b,true)) ∧ pullPlaneDet u v ≠ 0 ∧
      B.direction b.val = decide (0 < f (τ (b,false)) 2 - f (τ (b,true)) 2) ∧
      B.sign b.val = decide (0 < (f (τ (b,false)) 2 - f (τ (b,true)) 2) * pullPlaneDet u v)) ∧
    (∀ u v, u ≠ v → pullProjection (f u) = pullProjection (f v) →
      ∃ b e, u = τ (b,e) ∧ v = τ (b,!e))

theorem IndependentDeletion.RegularGaussSlice.realizes_long_diagram
    {n r : ℕ} (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B) :
    let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    ∃ (a : D.Retained x) (cut : PolygonLongCut P a N j),
      RealizesLongDiagram (cut.arc.long cut.coneBound) B := by
  obtain ⟨a,c,τ,hi,ho,hpair,hs,hcomplete⟩ :=
    hreg.long_cut_complete_visits D hn hrot p hp N j hj t hgp x B hrep
  refine ⟨a,c,c.arc.long_embedding _,⟨c.arc.radius,?_⟩,τ,hi,ho,hpair,hs,hcomplete⟩
  intro s h
  rcases le_abs.mp h with h | h
  · exact c.arc.long_right_tail _ _ h
  · exact c.arc.long_left_tail _ _ (by linarith)

def CompactTraceInvariant {G : Type*} (V : Set (OnePoint PullSpace) → G) : Prop :=
  ∀ s t, (∃ H : AmbientIsotopy (OnePoint PullSpace), H.homeomorph 1 '' s = t) → V s = V t

def euclideanTraceValue {G : Type*} (V : Set (OnePoint PullSpace) → G) (s : Set Point3) : G :=
  V (((↑) : PullSpace → OnePoint PullSpace) '' s)

theorem CompactTraceInvariant.euclidean {G : Type*} {V : Set (OnePoint PullSpace) → G}
    (hV : CompactTraceInvariant V) : TraceIsotopyInvariant (euclideanTraceValue V) := by
  rintro s t ⟨H,hH⟩
  apply hV
  refine ⟨H.onePoint,?_⟩
  rw [Set.image_image,← hH,Set.image_image]
  rfl

/-- One formula on long embeddings and their complete diagrams. This
hypothesis mentions neither inscribed polygons nor deletion choices. -/
def BoundedLongGaussFormula {G : Type*} [AddCommGroup G] (d : ℕ)
    (V : Set (OnePoint PullSpace) → G) (weight : ArrowShape → G) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (f : ℝ → PullSpace) (B : DiagramData A),
    RealizesLongDiagram f B → V (longClosureTrace f) = shapeValue weight d B

theorem BoundedLongGaussFormula.on_polygon {G : Type*} [AddCommGroup G] {d : ℕ}
    {V : Set (OnePoint PullSpace) → G} {weight : ArrowShape → G}
    (h : BoundedLongGaussFormula d V weight) (hV : CompactTraceInvariant V) :
    BoundedPolygonGaussFormula d (euclideanTraceValue V) weight := by
  intro n r hn D hrot p hp N j hj t hgp hreg x B hrep
  obtain ⟨a,c,hr⟩ := hreg.realizes_long_diagram D hn hrot p hp N j hj t hgp x B hrep
  let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
  have hvalue : euclideanTraceValue V P.trace = V (longClosureTrace (c.arc.long c.coneBound)) :=
    hV _ _ ⟨c.closure,c.closure_trace⟩
  apply hvalue.trans
  exact @h (DeletionGaussLabel D) (Fintype.ofFinite _) _ (c.arc.long c.coneBound) B hr

theorem analytic_circle_4d_of_long_formula {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (L : ℝ) [Fact (0 < L)] (K : Circle → Point3) (hK : IsEmbedding K)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => angularLift L K s i) t)
    (hreg : ∀ t, sourceVelocity (angularLift L K) t ≠ 0)
    (hplane : ¬ Coplanar ℝ (range K)) (V : Set (OnePoint PullSpace) → G)
    (hV : CompactTraceInvariant V) (weight : ArrowShape → G) (formula : BoundedLongGaussFormula d V weight)
    (hsource : euclideanTraceValue V (range K) ≠ 0) :
    let γ := angularLift L K
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
      (numberedPolygon hn (fun i => γ (u i))).HasSimpleEdges ∧
      euclideanTraceValue V (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0 ∧
      ∀ (N : ℕ) (hN : 4*d ≤ N), ∃ w : Fin N → ℝ,
        w ∈ orderedParameterChamber N 0 L ∧ w ∉ coplanarityWalls γ N ∧
        (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).HasSimpleEdges ∧
        TraceAmbientRelated (numberedPolygon hn (fun i => γ (u i))).trace
          (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).trace ∧
        euclideanTraceValue V (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).trace ≠ 0 :=
  analytic_circle_4d_remanence hd L K hK hγ hreg hplane _ hV.euclidean weight
    (formula.on_polygon hV) hsource

end
end KnotRemanence
