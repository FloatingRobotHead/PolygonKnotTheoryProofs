module

public import KnotRemanence.ArbitraryProtectedSelection
public import KnotRemanence.GeometricGaussCancellation

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

noncomputable local instance {n r : ℕ} (D : IndependentDeletion (Fin n) r) :
    Fintype (DeletionGaussLabel D) := Fintype.ofFinite _

def TraceIsotopyInvariant {G : Type*} (v : Set Point3 → G) : Prop :=
  ∀ s t, TraceAmbientRelated s t → v s = v t

/-- The bounded-diagram input concerns only regular projected polygon slices.
It includes the application of the long-knot formula to the indicated cut. -/
def BoundedPolygonGaussFormula {G : Type*} [AddCommGroup G]
    (d : ℕ) (v : Set Point3 → G) (weight : ArrowShape → G) : Prop :=
  ∀ {n r : ℕ} (hn : 5 ≤ n) (D : IndependentDeletion (Fin n) r)
    (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ),
    VertexGeneralPosition (p t) → D.RegularGaussSlice p hp N j hj t →
    ∀ x (B : DiagramData (DeletionGaussLabel D)),
      (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B →
      v (((numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot
        (by simpa using hn) x).trace) = shapeValue weight d B

/-- The exact minimality premise among generic, cyclically ordered polygons. -/
def SmallerOrderedValuesZero {G : Type*} [Zero G] (γ : ℝ → Point3) (a b : ℝ)
    (v : Set Point3 → G) (n : ℕ) : Prop :=
  ∀ m (hm : 3 ≤ m), m < n → ∀ w : Fin m → ℝ,
    w ∈ orderedParameterChamber m a b → w ∉ coplanarityWalls γ m →
    VertexGeneralPosition (fun i => γ (w i)) →
    v (numberedPolygon hm (fun i => γ (w i))).trace = 0

theorem orderedDeletion_value_zero {G : Type*} [Zero G] {n r : ℕ}
    (γ : ℝ → Point3) (a b : ℝ) (v : Set Point3 → G)
    (small : SmallerOrderedValuesZero γ a b v n)
    (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hw : u ∉ coplanarityWalls γ n)
    (D : IndependentDeletion (Fin n) r) (hrot : D.next = finRotate n) (hn : 5 ≤ n)
    (x : Cube r) (hx : x ≠ zeroCube r) :
    v (((numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u i))).delete D hrot
      (by simpa using hn) x).trace) = 0 := by
  obtain ⟨hm,w,hw',htrace,emb,he⟩ := ordered_deletion_is_numbered γ a b u hu D hrot hn x
  rw [← htrace]
  have hsmall : (D.vertices x).card < n := by
    simpa using D.vertices_strictly_smaller x hx
  apply small _ hm hsmall w hw'
  · rintro ⟨q,hq,hz⟩
    apply hw
    refine ⟨emb ∘ q, emb.injective.comp hq,?_⟩
    simpa only [configurationVolume,Function.comp_apply,← he] using hz
  · have gp := vertexGeneralPosition_of_off_walls γ u (by omega) hw
    convert gp.restrict emb emb.injective using 1
    funext i
    exact congrArg γ (he i)

/-- At every transverse crossing, abundance of deletions follows after
rotating the two protected edges for the selection procedure. The smaller
states are checked against ordered-source minimality. -/
theorem PolygonCrossingEvent.ordered_jump_of_formula {G : Type*} [AddCommGroup G]
    {n d : ℕ} (hd : 1 ≤ d) (hn : 4*d < n)
    (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (a b τ : ℝ)
    (hp : ∀ i, Continuous (fun t => γ (u t i)))
    (hinj : Function.Injective (fun i => γ (u τ i)))
    (hb : u τ ∉ badConfigurations γ n)
    (hoff : ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ n)
    (P : CyclicPolygon (Fin n) Point3) (hP : P.next = finRotate n)
    (e : PolygonCrossingEvent P (fun t i => γ (u t i)) τ)
    (v : Set Point3 → G) (weight : ArrowShape → G)
    (formula : BoundedPolygonGaussFormula d v weight)
    (small : SmallerOrderedValuesZero γ a b v n) :
    ∃ U ∈ 𝓝 τ, ∀ t ∈ U, ∀ w ∈ U, t ≠ τ → w ≠ τ →
      u t ∈ orderedParameterChamber n a b → u w ∈ orderedParameterChamber n a b →
      v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u t i))).trace =
        v (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u w i))).trace := by
  let hn3 : 3 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  obtain ⟨r,hr,D,hD,hl,hln,hR,hRn⟩ := arbitrary_protected_selection hd hn
    (P.withPoints (fun i => γ (u τ i))) hP e.nonadjacent
  have hrot : D.next = finRotate n := hD.trans hP
  obtain ⟨N,j,hj,U,hU,hregular,marked,_,hC⟩ := e.exists_deletion_gauss P γ u τ hp hinj hb hoff D
    hD hrot hn5 hl hln hR hRn
  let V := U ∩ {t | t ≠ τ → u t ∉ coplanarityWalls γ n}
  refine ⟨V,inter_mem hU hoff,?_⟩
  intro t ht w hw htτ hwτ htD hwD
  have htW := ht.2 htτ
  have hwW := hw.2 hwτ
  let Pt := numberedPolygon hn3 (fun i => γ (u t i))
  let Pw := numberedPolygon hn3 (fun i => γ (u w i))
  let plus (x : Cube r) := v (Pt.delete D hrot (by simpa using hn5) x).trace
  let minus (x : Cube r) := v (Pw.delete D hrot (by simpa using hn5) x).trace
  have hgp (s : ℝ) (hs : u s ∉ coplanarityWalls γ n) :
      VertexGeneralPosition (fun i => γ (u s i)) :=
    vertexGeneralPosition_of_off_walls γ (u s) (by omega) hs
  obtain ⟨C,_,hplus,hminus⟩ := hC t ht.1 w hw.1
  have hpval (x : Cube r) : plus x = shapeValue weight d (C.plus.diagram x) :=
    formula hn5 D hrot _ hp N j hj t (hgp t htW) (hregular t ht.1) x _ (hplus x)
  have hmval (x : Cube r) : minus x = shapeValue weight d (C.minus.diagram x) :=
    formula hn5 D hrot _ hp N j hj w (hgp w hwW) (hregular w hw.1) x _ (hminus x)
  have hz : altSum r (fun x => plus x-minus x) = 0 := by
    simpa only [hpval,hmval,shapeValue] using shape_formula_jump_cancels C weight hr
  have hzero := origin_eq_zero_of_cancellation _ hz (by
    intro x hx
    have ht0 : plus x = 0 :=
      orderedDeletion_value_zero γ a b v small _ htD htW D hrot hn5 x hx
    have hw0 : minus x = 0 :=
      orderedDeletion_value_zero γ a b v small _ hwD hwW D hrot hn5 x hx
    rw [ht0,hw0,sub_self])
  change v Pt.trace = v Pw.trace
  have he : plus (zeroCube r) - minus (zeroCube r) = v Pt.trace-v Pw.trace := by
    unfold plus minus
    rw [Pt.delete_zero_trace D hrot (by simpa using hn5),
      Pw.delete_zero_trace D hrot (by simpa using hn5)]
  have h := sub_eq_zero.mp (he.symm.trans hzero)
  exact h

theorem finite_complement_dense_connected {X : Type*} [TopologicalSpace X] [T1Space X]
    [PreconnectedSpace X] [Nontrivial X] (W : Set X) (hW : W.Finite) : Dense Wᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra h
  obtain ⟨x,hx⟩ := hne
  have hsub : U ⊆ W := by
    intro y hy
    by_contra hn
    exact h ⟨y,hy,hn⟩
  have he : U \ (W \ {x}) = {x} := by
    ext y
    constructor
    · rintro ⟨hy,hny⟩
      by_contra hyx
      exact hny ⟨hsub hy,hyx⟩
    · intro hy
      have hyx := mem_singleton_iff.mp hy
      subst y
      exact ⟨hx,fun hz => hz.2 (mem_singleton x)⟩
  have hopen : IsOpen ({x} : Set X) := he ▸ hU.sdiff (hW.subset diff_subset).isClosed
  have hall := IsClopen.eq_univ ⟨isClosed_singleton,hopen⟩ (singleton_nonempty x)
  obtain ⟨y,hy⟩ := exists_ne x
  exact hy (mem_singleton_iff.mp (hall ▸ mem_univ y))

/-- Locally equal regular values connect across a finite set of walls. -/
theorem wall_free_value_gluing {G : Type*} (f : unitInterval → G)
    (W : Set unitInterval) (hW : W.Finite)
    (hloc : ∀ x : unitInterval, ∃ U ∈ 𝓝 x, ∀ s ∈ U, ∀ t ∈ U, s ∉ W → t ∉ W → f s = f t)
    (h₀ : (0 : unitInterval) ∉ W) (h₁ : (1 : unitInterval) ∉ W) : f 0 = f 1 := by
  apply connected_dense_local_relation univ Wᶜ isPreconnected_univ
    (finite_complement_dense_connected W hW) (fun s t => f s = f t) Eq.trans _ 0 1
    (mem_univ _) (mem_univ _) h₀ h₁
  intro x _
  obtain ⟨U,hU,h⟩ := hloc x
  obtain ⟨V,hVU,hV,hx⟩ := mem_nhds_iff.mp hU
  exact ⟨V,hV,hx,subset_univ _,fun s hs hsw t ht htw => h s (hVU hs) t (hVU ht) hsw htw⟩

end
end KnotRemanence
