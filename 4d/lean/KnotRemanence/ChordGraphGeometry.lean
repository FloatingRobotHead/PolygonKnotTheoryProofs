module

public import KnotRemanence.GenericPolygons

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

/-- An arbitrarily large finite label set has spatially generic positions. -/
theorem finite_spatial_general_position (V : Type*) [Fintype V] :
    ∃ p : V → Fin 3 → ℝ, VertexGeneralPosition p := by
  let γ (t : ℝ) : Fin 3 → ℝ := ![t,t^2,t^3]
  have ha (i : Fin 3) (t : ℝ) : AnalyticAt ℝ (fun s => γ s i) t := by
    fin_cases i
    · exact analyticAt_id
    · exact analyticAt_id.pow 2
    · exact analyticAt_id.pow 3
  have hw : HasSpatialWitness γ := by
    refine ⟨![0,1,2,3],?_⟩
    norm_num [configurationVolume,scalarTriple,γ,Pi.sub_apply]
  obtain ⟨p,_,hp⟩ := nonplanar_exists_vertexGeneralPosition
    (n := Fintype.card V + 4) γ ha (hasSpatialWitness_iff_not_coplanar γ |>.mp hw)
    (by omega) univ isOpen_univ univ_nonempty
  let e : V ↪ Fin (Fintype.card V + 4) := (Fintype.equivFin V).toEmbedding.trans
    (Fin.castLEEmb (by omega))
  exact ⟨(fun i => γ (p i)) ∘ e,hp.restrict e e.injective⟩

/-- In a generic straight-line graph, edges with unequal endpoint sets can
meet only at a vertex common to both endpoint sets. -/
theorem generic_graph_edges_meet_at_common_vertex
    {V : Type*} (p : V → Fin 3 → ℝ) (hp : VertexGeneralPosition p)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hsets : ({a,b} : Set V) ≠ {c,d})
    {z : Fin 3 → ℝ} (hz₁ : z ∈ segment ℝ (p a) (p b))
    (hz₂ : z ∈ segment ℝ (p c) (p d)) :
    ∃ v ∈ ({a,b} : Set V) ∩ {c,d}, z = p v := by
  have adjacent (i j k : V) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h₁ : z ∈ segment ℝ (p i) (p j)) (h₂ : z ∈ segment ℝ (p j) (p k)) : z = p j := by
    have hi := hp.triples ![i,j,k] (three_indices_injective i j k hij hik hjk)
    exact independent_adjacent_edges_meet_only_at (p ∘ ![i,j,k]) hi
      (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) h₁ h₂
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := fun he => hsets (by rw [he])
    rw [segment_symm] at hz₁
    exact ⟨a,by simp,adjacent b a d hab.symm hbd hcd hz₁ hz₂⟩
  by_cases had : a = d
  · subst d
    have hbc : b ≠ c := fun he => hsets (by rw [he]; ext v; simp [or_comm])
    rw [segment_symm] at hz₁ hz₂
    exact ⟨a,by simp,adjacent b a c hab.symm hbc hcd.symm hz₁ hz₂⟩
  by_cases hbc : b = c
  · subst c
    exact ⟨b,by simp,adjacent a b d hab had hcd hz₁ hz₂⟩
  by_cases hbd : b = d
  · subst d
    rw [segment_symm] at hz₂
    exact ⟨b,by simp,adjacent a b c hab hac hcd.symm hz₁ hz₂⟩
  have he := generic_edges_disjoint p hp.quadruples ![a,b,c,d]
    (four_indices_injective a b c d hab hac had hbc hbd hcd)
  exact (Set.disjoint_left.mp he hz₁ hz₂).elim

/-- Two private vertices per arc handle both parallel arcs and loops in a
word whose label occurrences are to be identified. -/
abbrev ChordWalkVertex (V : Type*) (n : ℕ) := V ⊕ (Fin n × Bool)

def chordWalkEdgeStart {V : Type*} {n : ℕ} (w : Fin (n+1) → V) (i : Fin n) :
    Fin 3 → ChordWalkVertex V n :=
  ![Sum.inl (w i.castSucc), Sum.inr (i,false), Sum.inr (i,true)]

def chordWalkEdgeEnd {V : Type*} {n : ℕ} (w : Fin (n+1) → V) (i : Fin n) :
    Fin 3 → ChordWalkVertex V n :=
  ![Sum.inr (i,false), Sum.inr (i,true), Sum.inl (w i.succ)]

theorem chordWalkEdge_distinct_vertices {V : Type*} {n : ℕ} (w : Fin (n+1) → V)
    (i : Fin n) (e : Fin 3) : chordWalkEdgeStart w i e ≠ chordWalkEdgeEnd w i e := by
  fin_cases e <;> simp [chordWalkEdgeStart,chordWalkEdgeEnd]

theorem chordWalkEdge_endpoint_set_injective {V : Type*} {n : ℕ} (w : Fin (n+1) → V) :
    Function.Injective (fun ie : Fin n × Fin 3 =>
      ({chordWalkEdgeStart w ie.1 ie.2,chordWalkEdgeEnd w ie.1 ie.2} : Set (ChordWalkVertex V n))) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have h₁ := Set.ext_iff.mp h (Sum.inr (i,false))
  have h₂ := Set.ext_iff.mp h (Sum.inr (i,true))
  fin_cases e <;> fin_cases f <;>
    simp [chordWalkEdgeStart,chordWalkEdgeEnd] at h₁ h₂ ⊢ <;> grind

/-- The abstract chord graph of any finite word has a straight-segment
realization after subdivision, with no accidental intersections.
This statement concerns the spatial graph before prescribing tangent rays
or asking for a descending planar projection. -/
theorem chordWalk_spatial_realization {V : Type*} [Fintype V] {n : ℕ}
    (w : Fin (n+1) → V) :
    ∃ p : ChordWalkVertex V n → Fin 3 → ℝ,
      Function.Injective p ∧
      ∀ (a b : Fin n × Fin 3) (z : Fin 3 → ℝ), a ≠ b →
        z ∈ segment ℝ (p (chordWalkEdgeStart w a.1 a.2)) (p (chordWalkEdgeEnd w a.1 a.2)) →
        z ∈ segment ℝ (p (chordWalkEdgeStart w b.1 b.2)) (p (chordWalkEdgeEnd w b.1 b.2)) →
        ∃ v ∈ ({chordWalkEdgeStart w a.1 a.2,chordWalkEdgeEnd w a.1 a.2} : Set _) ∩
          {chordWalkEdgeStart w b.1 b.2,chordWalkEdgeEnd w b.1 b.2}, z = p v := by
  obtain ⟨p,hp⟩ := finite_spatial_general_position (ChordWalkVertex V n)
  refine ⟨p,hp.injective, fun a b z hne h₁ h₂ => ?_⟩
  exact generic_graph_edges_meet_at_common_vertex p hp
    (chordWalkEdge_distinct_vertices w a.1 a.2) (chordWalkEdge_distinct_vertices w b.1 b.2)
    ((chordWalkEdge_endpoint_set_injective w).ne hne) h₁ h₂

end
end KnotRemanence
