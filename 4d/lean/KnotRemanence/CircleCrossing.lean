module

public import KnotRemanence.PolygonCircle
public import KnotRemanence.CrossingIsolation
public import KnotRemanence.AmbientMotionGluing

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

def CyclicPolygon.circleMotion (P : CyclicPolygon I Point3) (a : I) (p : I → Point3) :
    Circle → Point3 :=
  (P.withPoints p).realization ∘ (P.circleDomain a).symm

theorem CyclicPolygon.circleMotion_isEmbedding (P : CyclicPolygon I Point3) (a : I)
    (p : I → Point3) (hp : (P.withPoints p).HasSimpleEdges) :
    IsEmbedding (P.circleMotion a p) :=
  ((P.withPoints p).realization_isClosedEmbedding hp).isEmbedding.comp (P.circleDomain a).symm.isEmbedding

theorem CyclicPolygon.circleMotion_ambient {P : CyclicPolygon I Point3} (a : I) {p q : I → Point3}
    (h : AmbientRelated (P.withPoints p).realization (P.withPoints q).realization) :
    AmbientRelated (P.circleMotion a p) (P.circleMotion a q) := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H,fun x => hH ((P.circleDomain a).symm x)⟩

theorem CyclicPolygon.circle_motion_extends_ambient [DecidableEq I]
    (P : CyclicPolygon I Point3) (a : I) (p : unitInterval → I → Point3)
    (hp : ∀ i, Continuous (fun t => p t i)) (hs : ∀ t, (P.withPoints (p t)).HasSimpleEdges) :
    ∃ H : AmbientIsotopy Point3, ∀ t x, H.homeomorph t (P.circleMotion a (p 0) x) =
      P.circleMotion a (p t) x := by
  obtain ⟨H,hH⟩ := P.simple_motion_extends_ambient p hp hs
  exact ⟨H,fun t x => hH t ((P.circleDomain a).symm x)⟩

/-- The singular slice is a map of the actual circle with a double point
having two distinct preimages. The glued endpoint identifications do not
identify those preimages. -/
theorem PolygonCrossingEvent.circle_double_point
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (a : I) (hinj : Function.Injective (p τ))
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (p τ ∘ q)) :
    ∃ (z : Point3) (x y : Circle), x ≠ y ∧
      ∀ w : Circle, P.circleMotion a (p τ) w = z ↔ w = x ∨ w = y := by
  obtain ⟨z,s,t,hs,ht,hfiber⟩ := e.double_point_fiber hinj htr
  let L : CyclicEdgeDomain P.next := Quotient.mk (cyclicEdgeSetoid P.next) (e.left,s)
  let R : CyclicEdgeDomain P.next := Quotient.mk (cyclicEdgeSetoid P.next) (e.right,t)
  have hs' : s ≠ 1 := fun h => hs.2.ne (congrArg Subtype.val h)
  have ht' : t ≠ 1 := fun h => ht.2.ne (congrArg Subtype.val h)
  have hne : L ≠ R := by
    intro h
    have hk : edgeNormalize P.next (e.left,s) = edgeNormalize P.next (e.right,t) :=
      Quotient.exact h
    rw [show edgeNormalize P.next (e.left,s) = (e.left,s) by simp [edgeNormalize,hs'],
      show edgeNormalize P.next (e.right,t) = (e.right,t) by simp [edgeNormalize,ht']] at hk
    exact e.nonadjacent.1 (congrArg Prod.fst hk)
  refine ⟨z,P.circleDomain a L,P.circleDomain a R,(P.circleDomain a).injective.ne hne,fun w => ?_⟩
  obtain ⟨u,hu⟩ := Quotient.exists_rep ((P.circleDomain a).symm w)
  let v : CyclicEdgeDomain P.next := Quotient.mk (cyclicEdgeSetoid P.next) u
  have hv : v = (P.circleDomain a).symm w := hu
  have hw : w = P.circleDomain a v := by rw [hv,Homeomorph.apply_symm_apply]
  have heval : P.circleMotion a (p τ) w = (P.withPoints (p τ)).edgeEval u := by
    change (P.withPoints (p τ)).realization ((P.circleDomain a).symm w) = _
    rw [← hv]
    rfl
  rw [heval]
  constructor
  · intro h
    rcases (hfiber u).mp h with h | h
    · left
      rw [hw]
      exact congrArg (fun a' => P.circleDomain a (Quotient.mk _ a')) h
    · right
      rw [hw]
      exact congrArg (fun a' => P.circleDomain a (Quotient.mk _ a')) h
  · intro h
    rcases h with h | h
    · have he := (P.circleDomain a).injective (hw.symm.trans h)
      have hval := (hfiber (e.left,s)).mpr (Or.inl rfl)
      change (P.withPoints (p τ)).realization v = z
      rw [he]
      exact hval
    · have he := (P.circleDomain a).injective (hw.symm.trans h)
      have hval := (hfiber (e.right,t)).mpr (Or.inr rfl)
      change (P.withPoints (p τ)).realization v = z
      rw [he]
      exact hval

/-- The oriented resolution sign is the determinant of the strand directions
and the actual separation in space. Its sign reverses across the wall. -/
theorem PolygonCrossingEvent.oriented_resolution_sign
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (hp : ∀ i, Continuous (fun t => p t i)) :
    let U := fun t => p t (P.next e.left)-p t e.left
    let V := fun t => p t (P.next e.right)-p t e.right
    let sep := fun t => p t e.left+e.leftPosition t • U t-
      (p t e.right+e.rightPosition t • V t)
    ∀ᶠ t in 𝓝 τ,
      (τ < t → 0 < e.slope * scalarTriple (U t) (V t) (sep t)) ∧
      (t < τ → e.slope * scalarTriple (U t) (V t) (sep t) < 0) ∧
      ∀ s r h : ℝ, p t e.left+s • U t = p t e.right+r • V t+h • e.normal →
        s = e.leftPosition t ∧ r = e.rightPosition t ∧ h = e.height t := by
  dsimp
  let U (t : ℝ) := p t (P.next e.left)-p t e.left
  let V (t : ℝ) := p t (P.next e.right)-p t e.right
  let δ (t : ℝ) := scalarTriple (U t) (V t) e.normal
  have hδ : Continuous δ :=
    continuous_scalarTriple ((hp _).sub (hp _)) ((hp _).sub (hp _)) continuous_const
  have hδ₀ : 0 < δ τ := by
    change 0 < scalarTriple (U τ) (V τ) e.normal
    rw [e.normal_eq_cross]
    exact triple_crossProduct_pos _ _ e.transverseDirections
  filter_upwards [e.localModel,e.changesSign,hδ.continuousAt (Ioi_mem_nhds hδ₀)] with t hl hs hd
  have hd' : 0 < δ t := hd
  have hsep : p t e.left+e.leftPosition t • U t-
      (p t e.right+e.rightPosition t • V t) = e.height t • e.normal := by
    have h := hl.2.2
    change p t e.left+e.leftPosition t • U t = p t e.right+e.rightPosition t • V t+e.height t • e.normal at h
    linear_combination (norm := abel) h
  have he : scalarTriple (U t) (V t) (e.height t • e.normal) = e.height t*δ t := by
    simp only [scalarTriple,Pi.smul_apply,smul_eq_mul,δ]
    ring
  change (τ < t → 0 < e.slope * scalarTriple (U t) (V t) _) ∧
    (t < τ → e.slope * scalarTriple (U t) (V t) _ < 0) ∧ _
  rw [hsep,he,← mul_assoc]
  refine ⟨fun ht => mul_pos (hs.1 ht) hd',fun ht => mul_neg_of_neg_of_pos (hs.2.1 ht) hd',?_⟩
  intro s r h hh
  exact projected_crossing_coordinates_unique _ _ _ _ _ hd'.ne' _ _ _ _ _ _ hh hl.2.2

/-- The ambient knot classes of the two resolutions are stable under any
choice of sufficiently near regular slices on their respective sides. -/
theorem PolygonCrossingEvent.stable_circle_resolutions
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (base : I) (hp : ∀ i, Continuous (fun t => p t i)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ a b : ℝ, a ≤ b →
        ((τ-ε < a ∧ b < τ) ∨ (τ < a ∧ b < τ+ε)) →
        AmbientRelated (P.circleMotion base (p a)) (P.circleMotion base (p b)) := by
  obtain ⟨ε,hε,h⟩ := e.stable_sided_resolutions hp
  exact ⟨ε,hε,fun a b hab hs => P.circleMotion_ambient base (h a b hab hs)⟩

/-- Each certified staircase has a geometric crossing classification at its
exceptional times, acting on the actual circle-parametrized knots. -/
theorem certified_staircase_circle_event {m n : ℕ}
    (P : CyclicPolygon (Fin n) Point3) (hn : 4 ≤ n) (base : Fin n)
    (γ : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (left right : Fin m) (anchors : (Fin m × Fin n) → ℝ)
    (hB : ∀ t, staircasePath left right anchors t ∉ badConfigurations γ n)
    (hI : ∀ t, Function.Injective (fun i => γ (staircasePath left right anchors t i)))
    (hC : ∀ k : Fin (n+1), corner left right k.val anchors ∉ coplanarityWalls γ n)
    (j : Fin n) (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
    let p := fun t i => γ (coordinateStep left right j anchors t i)
    (∀ᶠ t in 𝓝 τ, AmbientRelated (P.circleMotion base (p τ)) (P.circleMotion base (p t))) ∨
      Nonempty (PolygonCrossingEvent P p τ) := by
  obtain ⟨s,hs⟩ := coordinateStep_mem_staircase left right anchors j τ hτ
  have hi : Function.Injective (fun i => γ (coordinateStep left right j anchors τ i)) := by
    rw [← hs]
    exact hI s
  have hb : coordinateStep left right j anchors τ ∉ badConfigurations γ n := by
    rw [← hs]
    exact hB s
  rcases coordinate_step_polygon_event P hn γ hγ left right j anchors τ
    (hC ⟨j.val,by omega⟩) hi hb with h | h
  · exact Or.inl (h.mono (fun _ ht => P.circleMotion_ambient base ht))
  · exact Or.inr h

end
end KnotRemanence
