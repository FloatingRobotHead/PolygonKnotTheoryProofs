module

public import KnotRemanence.CrossingCoordinates

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

variable {I : Type*} [Fintype I]

def CyclicPolygon.Nonadjacent (P : CyclicPolygon I Point3) (i j : I) : Prop :=
  i ≠ j ∧ P.next i ≠ j ∧ P.next j ≠ i

def CyclicPolygon.EdgeCollision (P : CyclicPolygon I Point3) (i j : I) : Prop :=
  ∃ x : Point3, x ∈ segment ℝ (P.point i) (P.point (P.next i)) ∧
    x ∈ segment ℝ (P.point j) (P.point (P.next j))

theorem CyclicPolygon.simple_iff_no_collision (P : CyclicPolygon I Point3)
    (hinj : Function.Injective P.point)
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (P.point ∘ q)) :
    P.HasSimpleEdges ↔ ∀ i j, P.Nonadjacent i j → ¬ P.EdgeCollision i j := by
  constructor
  · rintro h i j ⟨hij,hni,hnj⟩ ⟨x,hi,hj⟩
    exact (h.2 i j hij x hi hj).elim (fun h => hni h.1) (fun h => hnj h.1)
  · intro h
    refine ⟨hinj,fun i j hij x hi hj => ?_⟩
    have hcorner (k : I) (x : Point3)
        (h₁ : x ∈ segment ℝ (P.point k) (P.point (P.next k)))
        (h₂ : x ∈ segment ℝ (P.point (P.next k)) (P.point (P.next (P.next k)))) :
        x = P.point (P.next k) := by
      let q : Fin 3 → I := ![k,P.next k,P.next (P.next k)]
      have hq : Function.Injective q :=
        three_indices_injective _ _ _ (P.next_ne k).symm (P.next_next_ne k).symm
          (P.next_ne (P.next k)).symm
      exact independent_adjacent_edges_meet_only_at (P.point ∘ q) (htr q hq)
        (a := 0) (b := 1) (c := 2) (by decide) h₁ h₂
    by_cases hni : P.next i = j
    · exact Or.inl ⟨hni,by simpa only [hni] using hcorner i x hi (by simpa only [hni] using hj)⟩
    by_cases hnj : P.next j = i
    · exact Or.inr ⟨hnj,by simpa only [hnj] using hcorner j x hj (by simpa only [hnj] using hi)⟩
    exact (h i j ⟨hij,hni,hnj⟩ ⟨x,hi,hj⟩).elim

theorem affineIndependent_of_triple_normal_ne_zero (A B C : Point3)
    (h : crossProduct (B-A) (C-A) ≠ 0) :
    AffineIndependent ℝ ![A,B,C] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  apply (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))).mp
  have hli := crossProduct_ne_zero_iff_linearIndependent.mp h
  convert hli using 1
  funext i
  fin_cases i <;> rfl

theorem off_bad_affineIndependent_triples {n : ℕ} (γ : ℝ → Point3) (u : Fin n → ℝ)
    (hu : u ∉ badConfigurations γ n) (q : Fin 3 → Fin n) (hq : Function.Injective q) :
    AffineIndependent ℝ ((fun i => γ (u i)) ∘ q) := by
  have h := affineIndependent_of_triple_normal_ne_zero _ _ _
    (off_bad_triple_normal_ne_zero γ u hu q hq)
  convert h using 1
  funext i
  fin_cases i <;> rfl

theorem CyclicPolygon.nonadjacent_indices_injective (P : CyclicPolygon I Point3)
    {i j : I} (h : P.Nonadjacent i j) :
    Function.Injective (![i,P.next i,j,P.next j] : Fin 4 → I) :=
  four_indices_injective i (P.next i) j (P.next j) (P.next_ne i).symm
    h.1 h.2.2.symm h.2.1 (P.next.injective.ne h.1) (P.next_ne j).symm

theorem CyclicPolygon.collision_in_edge_interiors (P : CyclicPolygon I Point3)
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (P.point ∘ q))
    {i j : I} (hij : P.Nonadjacent i j) (h : P.EdgeCollision i j) :
    ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧
      P.point i + s • (P.point (P.next i)-P.point i) =
      P.point j + t • (P.point (P.next j)-P.point j) := by
  let q : Fin 4 → I := ![i,P.next i,j,P.next j]
  have hq : Function.Injective q := P.nonadjacent_indices_injective hij
  have hav (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      P.point (q a) ∉ segment ℝ (P.point (q b)) (P.point (q c)) :=
    three_point_vertex_avoids_edge (P.point ∘ (q ∘ ![a,b,c]))
      (htr _ (hq.comp (three_indices_injective _ _ _ hab hac hbc)))
  obtain ⟨z,hi,hj⟩ := h
  rw [segment_eq_image_lineMap] at hi hj
  obtain ⟨s,hs,he⟩ := hi
  obtain ⟨t,ht,hf⟩ := hj
  have hsi : s ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
    · intro heq
      have hz : z = P.point i := by rw [← he,← heq,AffineMap.lineMap_apply_zero]
      have hh := lineMap_mem_segment ℝ (P.point j) (P.point (P.next j)) ht
      rw [hf,hz] at hh
      exact hav 0 2 3 (by decide) (by decide) (by decide) hh
    · intro heq
      have hz : z = P.point (P.next i) := by rw [← he,heq,AffineMap.lineMap_apply_one]
      have hh := lineMap_mem_segment ℝ (P.point j) (P.point (P.next j)) ht
      rw [hf,hz] at hh
      exact hav 1 2 3 (by decide) (by decide) (by decide) hh
  have hti : t ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro heq
      have hz : z = P.point j := by rw [← hf,← heq,AffineMap.lineMap_apply_zero]
      have hh := lineMap_mem_segment ℝ (P.point i) (P.point (P.next i)) hs
      rw [he,hz] at hh
      exact hav 2 0 1 (by decide) (by decide) (by decide) hh
    · intro heq
      have hz : z = P.point (P.next j) := by rw [← hf,heq,AffineMap.lineMap_apply_one]
      have hh := lineMap_mem_segment ℝ (P.point i) (P.point (P.next i)) hs
      rw [he,hz] at hh
      exact hav 3 0 1 (by decide) (by decide) (by decide) hh
  refine ⟨s,t,hsi,hti,?_⟩
  rw [add_comm (P.point i),add_comm (P.point j),← AffineMap.lineMap_apply_module',
    ← AffineMap.lineMap_apply_module',he,hf]

theorem crossing_directions_independent (A B C D : Point3) (s t : ℝ)
    (he : A+s • (B-A) = C+t • (D-C))
    (ht : t ≠ 0) (htr : crossProduct (B-A) (C-A) ≠ 0) :
    crossProduct (B-A) (D-C) ≠ 0 := by
  intro hn
  apply htr
  have hw : C-A = s • (B-A)-t • (D-C) := by
    linear_combination (norm := abel) -he
  rw [hw]
  have hh : crossProduct (B-A) (s • (B-A)-t • (D-C)) =
      (-t) • crossProduct (B-A) (D-C) := by
    funext k
    fin_cases k <;> simp [cross_apply,Pi.smul_apply,Pi.sub_apply] <;> ring
  rw [hh,hn,smul_zero]

theorem CyclicPolygon.collision_parameters_unique (P : CyclicPolygon I Point3)
    (i j : I) (hc : crossProduct (P.point (P.next i)-P.point i)
      (P.point (P.next j)-P.point j) ≠ 0)
    (s t s' t' : ℝ)
    (he : P.point i + s • (P.point (P.next i)-P.point i) =
      P.point j + t • (P.point (P.next j)-P.point j))
    (he' : P.point i + s' • (P.point (P.next i)-P.point i) =
      P.point j + t' • (P.point (P.next j)-P.point j)) :
    s = s' ∧ t = t' := by
  let U := P.point (P.next i)-P.point i
  let V := P.point (P.next j)-P.point j
  let N := crossProduct U V
  have hδ : scalarTriple U V N ≠ 0 := (triple_crossProduct_pos U V hc).ne'
  have hh : s • U - t • V = s' • U - t' • V := by
    change P.point i + s • U = P.point j + t • V at he
    change P.point i + s' • U = P.point j + t' • V at he'
    linear_combination (norm := abel) he-he'
  have h₁ := congrArg (fun w => scalarTriple w V N) hh
  have h₂ := congrArg (fun w => scalarTriple U w N) hh
  simp only [triple_first_cramer] at h₁
  simp only [triple_second_cramer] at h₂
  exact ⟨mul_right_cancel₀ hδ h₁,neg_injective (mul_right_cancel₀ hδ h₂)⟩

theorem range_edge_indices (i a j b : I) :
    range (![i,a,j,b] : Fin 4 → I) = ({i,a,j,b} : Set I) := by
  ext k
  constructor
  · rintro ⟨l,rfl⟩
    fin_cases l <;> simp
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem CyclicPolygon.nonadjacent_pairing_of_support_eq (P : CyclicPolygon I Point3)
    {i j k l : I}
    (hij : P.Nonadjacent i j) (hkl : P.Nonadjacent k l)
    (hs : range (![k,P.next k,l,P.next l] : Fin 4 → I) =
      range (![i,P.next i,j,P.next j] : Fin 4 → I)) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) ∨
    ((k = P.next i ∧ l = P.next j) ∨ (k = P.next j ∧ l = P.next i)) ∧
      P.next (P.next i) = j ∧ P.next (P.next j) = i := by
  classical
  let S : Set I := {i,P.next i,j,P.next j}
  have hs' : ({k,P.next k,l,P.next l} : Set I) = S := by
    rw [range_edge_indices,range_edge_indices] at hs
    exact hs
  have hk : k ∈ S := hs' ▸ (by simp : k ∈ ({k,P.next k,l,P.next l} : Set I))
  have hl : l ∈ S := hs' ▸ (by simp : l ∈ ({k,P.next k,l,P.next l} : Set I))
  have hk' : P.next k ∈ S := hs' ▸ (by simp : P.next k ∈ ({k,P.next k,l,P.next l} : Set I))
  have hl' : P.next l ∈ S := hs' ▸ (by simp : P.next l ∈ ({k,P.next k,l,P.next l} : Set I))
  change k = i ∨ k = P.next i ∨ k = j ∨ k = P.next j at hk
  change l = i ∨ l = P.next i ∨ l = j ∨ l = P.next j at hl
  change P.next k = i ∨ P.next k = P.next i ∨ P.next k = j ∨ P.next k = P.next j at hk'
  change P.next l = i ∨ P.next l = P.next i ∨ P.next l = j ∨ P.next l = P.next j at hl'
  have hki := P.next_next_ne i
  have hkj := P.next_next_ne j
  have hi := P.next_ne i
  have hj := P.next_ne j
  have hni := P.next_ne (P.next i)
  have hnj := P.next_ne (P.next j)
  have hInj := P.next.injective
  obtain ⟨hij,hani,hanj⟩ := hij
  obtain ⟨hkl,hkn,hlk⟩ := hkl
  grind

/-- On a cycle of length at least five, a four-vertex set cannot support two
different matchings by cycle edges. Two different matchings would close a
four-cycle which contains the entire orbit. -/
theorem CyclicPolygon.nonadjacent_pair_of_support_eq (P : CyclicPolygon I Point3)
    (hn : 5 ≤ Fintype.card I) {i j k l : I}
    (hij : P.Nonadjacent i j) (hkl : P.Nonadjacent k l)
    (hs : range (![k,P.next k,l,P.next l] : Fin 4 → I) =
      range (![i,P.next i,j,P.next j] : Fin 4 → I)) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  classical
  let S : Set I := {i,P.next i,j,P.next j}
  have hno : ¬ (P.next (P.next i) = j ∧ P.next (P.next j) = i) := by
    rintro ⟨ha,hb⟩
    have hclosed : MapsTo P.next S S := by
      intro z hz
      change z = i ∨ z = P.next i ∨ z = j ∨ z = P.next j at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [S,ha,hb]
    have hall : Function.Surjective (![i,P.next i,j,P.next j] : Fin 4 → I) := by
      intro z
      obtain ⟨m,hm⟩ := P.connected i z
      have hz : z ∈ S := hm ▸ hclosed.iterate m (by simp [S])
      change z ∈ ({i,P.next i,j,P.next j} : Set I) at hz
      rw [← range_edge_indices] at hz
      exact hz
    have hc := Fintype.card_le_of_surjective _ hall
    simp at hc
    omega
  rcases P.nonadjacent_pairing_of_support_eq hij hkl hs with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hno h.2).elim

/-- At a generic configuration a genuine polygon double point is supported
on exactly one unordered edge pair. -/
theorem polygon_collision_pair_unique {n : ℕ} (P : CyclicPolygon (Fin n) Point3)
    (hn : 5 ≤ n) (γ : ℝ → Point3) (u : Fin n → ℝ)
    (hp : P.point = fun i => γ (u i)) (hu : u ∉ badConfigurations γ n)
    {i j k l : Fin n} (hij : P.Nonadjacent i j) (hkl : P.Nonadjacent k l)
    (hi : P.EdgeCollision i j) (hk : P.EdgeCollision k l) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  obtain ⟨x,hx₁,hx₂⟩ := hi
  obtain ⟨y,hy₁,hy₂⟩ := hk
  apply P.nonadjacent_pair_of_support_eq (by simpa using hn) hij hkl
  exact off_bad_unique_geometric_wall γ u hu _ _
    (P.nonadjacent_indices_injective hkl) (P.nonadjacent_indices_injective hij)
    (P.collision_zero_volume γ u hp k l y hy₁ hy₂)
    (P.collision_zero_volume γ u hp i j x hx₁ hx₂)

/-- Two different segment pairings of the same four points cannot both cross
in their interiors if the first pair has independent direction vectors. -/
theorem crossed_pair_excludes_other_pairing (A B C D : Point3) (s t r w : ℝ)
    (hABCD : A+s • (B-A) = C+t • (D-C))
    (hBCDA : B+r • (C-B) = D+w • (A-D))
    (ht : t ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (hcross : crossProduct (B-A) (D-C) ≠ 0) : False := by
  let U := B-A
  let V := D-C
  let N := crossProduct U V
  have hδ : scalarTriple U V N ≠ 0 := (triple_crossProduct_pos U V hcross).ne'
  have hB : B = A+U := by dsimp [U]; abel
  have hC : C = A+s • U-t • V := by
    change A+s • U = C+t • V at hABCD
    linear_combination (norm := abel) -hABCD
  have hD : D = (A+s • U)+(1-t) • V := by
    have hDC : D = C+V := by dsimp [V]; abel
    rw [hDC,hC,sub_smul,one_smul]
    abel
  have hh := hBCDA
  rw [hB,hC,hD] at hh
  have hlin : (((1-r)+r*s)-(1-w)*s) • U -
      (r*t+(1-w)*(1-t)) • V = (0 : Point3) := by
    linear_combination (norm := module) hh
  have hV := congrArg (fun z => scalarTriple U z N) hlin
  simp only [triple_second_cramer] at hV
  have hzero : scalarTriple U 0 N = 0 := by simp [scalarTriple]
  rw [hzero,mul_eq_zero] at hV
  have hpos : 0 < r*t+(1-w)*(1-t) :=
    add_pos (mul_pos hr.1 ht.1) (mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr ht.2))
  exact (neg_ne_zero.mpr hpos.ne') (hV.resolve_right hδ)

theorem CyclicPolygon.edgeCollision_symm (P : CyclicPolygon I Point3) {i j : I}
    (h : P.EdgeCollision i j) : P.EdgeCollision j i := by
  obtain ⟨x,hi,hj⟩ := h
  exact ⟨x,hj,hi⟩

theorem CyclicPolygon.collision_pair_of_support_eq (P : CyclicPolygon I Point3)
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (P.point ∘ q))
    {i j k l : I} (hij : P.Nonadjacent i j) (hkl : P.Nonadjacent k l)
    (hi : P.EdgeCollision i j) (hk : P.EdgeCollision k l)
    (hs : range (![k,P.next k,l,P.next l] : Fin 4 → I) =
      range (![i,P.next i,j,P.next j] : Fin 4 → I)) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  rcases P.nonadjacent_pairing_of_support_eq hij hkl hs with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  obtain ⟨hstart,hend₁,hend₂⟩ := h
  obtain ⟨s,t,_,ht,hABCD⟩ := P.collision_in_edge_interiors htr hij hi
  have htr' : crossProduct (P.point (P.next i)-P.point i) (P.point j-P.point i) ≠ 0 := by
    apply independent_triple_normal_ne_zero
    have hi := htr (![i,P.next i,j]) (three_indices_injective _ _ _
      (P.next_ne i).symm hij.1 hij.2.1)
    convert hi using 1
    funext a
    fin_cases a <;> rfl
  have hcross := crossing_directions_independent _ _ _ _ s t hABCD ht.1.ne' htr'
  have halt : (P.Nonadjacent (P.next i) (P.next j)) ∧ P.EdgeCollision (P.next i) (P.next j) := by
    rcases hstart with ⟨hk',hl'⟩ | ⟨hk',hl'⟩
    · simpa only [← hk',← hl'] using ⟨hkl,hk⟩
    · rw [hk',hl'] at hkl hk
      exact ⟨⟨hkl.1.symm,hkl.2.2,hkl.2.1⟩,P.edgeCollision_symm hk⟩
  obtain ⟨r,w,hr,hw,hBCDA⟩ := P.collision_in_edge_interiors htr halt.1 halt.2
  rw [hend₁,hend₂] at hBCDA
  exact (crossed_pair_excludes_other_pairing _ _ _ _ s t r w hABCD hBCDA ht hr hw hcross).elim

/-- The collision pair is unique even for four vertices, using noncollinearity
to exclude a second pairing on the same support. -/
theorem polygon_collision_pair_unique_of_off_bad {n : ℕ} (P : CyclicPolygon (Fin n) Point3)
    (γ : ℝ → Point3) (u : Fin n → ℝ)
    (hp : P.point = fun i => γ (u i)) (hu : u ∉ badConfigurations γ n)
    {i j k l : Fin n} (hij : P.Nonadjacent i j) (hkl : P.Nonadjacent k l)
    (hi : P.EdgeCollision i j) (hk : P.EdgeCollision k l) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  have htr : ∀ q : Fin 3 → Fin n, Function.Injective q → AffineIndependent ℝ (P.point ∘ q) := by
    rw [hp]
    exact off_bad_affineIndependent_triples γ u hu
  apply P.collision_pair_of_support_eq htr hij hkl hi hk
  obtain ⟨x,hx₁,hx₂⟩ := hi
  obtain ⟨y,hy₁,hy₂⟩ := hk
  exact off_bad_unique_geometric_wall γ u hu _ _
    (P.nonadjacent_indices_injective hkl) (P.nonadjacent_indices_injective hij)
    (P.collision_zero_volume γ u hp k l y hy₁ hy₂)
    (P.collision_zero_volume γ u hp i j x hx₁ hx₂)

end
end KnotRemanence
