module

public import KnotRemanence.NumberedDeletionGauss

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

variable {n r : ℕ}

theorem IndependentDeletion.gaussPool_active (D : IndependentDeletion (Fin n) r)
    (a : DeletionGaussLabel D) (x : Cube r) :
    D.gaussPool.active a x = true ↔ D.edgeActive a.val.1 x = true ∧ D.edgeActive a.val.2 x = true := by
  simp [CandidatePool.active,IndependentDeletion.gaussPool,IndependentDeletion.edgeActive]

theorem IndependentDeletion.protected_original_active (D : IndependentDeletion (Fin n) r)
    {i : Fin n} (hi : D.label i = none) (hj : D.label (D.next i) = none) (x : Cube r) :
    D.edgeActive (.inl i) x = true :=
  (D.original_active_iff x i).mpr ⟨by simp [IndependentDeletion.removed,hi],
    by simp [IndependentDeletion.removed,hj]⟩

theorem IndependentDeletion.exists_marked_gaussLabel (D : IndependentDeletion (Fin n) r)
    (P : CyclicPolygon (Fin n) Point3) (hnext : D.next = P.next)
    {i j : Fin n} (h : P.Nonadjacent i j)
    (hi : D.label i = none) (hni : D.label (P.next i) = none)
    (hj : D.label j = none) (hnj : D.label (P.next j) = none) :
    ∃ a : DeletionGaussLabel D, (a.val.1 = .inl i ∧ a.val.2 = .inl j) ∨
      (a.val.1 = .inl j ∧ a.val.2 = .inl i) := by
  have hne : D.candidateRank (.inl i) ≠ D.candidateRank (.inl j) :=
    D.candidateRank_injective.ne (fun h' => h.1 (Sum.inl.inj h'))
  have ha := D.protected_original_active hi (hnext.symm ▸ hni) (zeroCube r)
  have hb := D.protected_original_active hj (hnext.symm ▸ hnj) (zeroCube r)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨(.inl i,.inl j),hlt,?_,zeroCube r,ha,hb⟩,Or.inl ⟨rfl,rfl⟩⟩
    simpa [IndependentDeletion.pairVertices,IndependentDeletion.edgeStart,
      IndependentDeletion.edgeEnd,hnext] using P.nonadjacent_indices_injective h
  · refine ⟨⟨(.inl j,.inl i),hgt,?_,zeroCube r,hb,ha⟩,Or.inr ⟨rfl,rfl⟩⟩
    simpa [IndependentDeletion.pairVertices,IndependentDeletion.edgeStart,
      IndependentDeletion.edgeEnd,hnext] using
      P.nonadjacent_indices_injective (i := j) (j := i) ⟨h.1.symm,h.2.2,h.2.1⟩

theorem IndependentDeletion.eq_marked_of_active_starts (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hrot : D.next = finRotate n) {i j : Fin n}
    {marked a : DeletionGaussLabel D} {x : Cube r}
    (hai : D.edgeActive a.val.1 x = true) (haj : D.edgeActive a.val.2 x = true)
    (hmi : D.edgeActive (.inl i) x = true) (hmj : D.edgeActive (.inl j) x = true)
    (hM : (marked.val.1 = .inl i ∧ marked.val.2 = .inl j) ∨
      (marked.val.1 = .inl j ∧ marked.val.2 = .inl i))
    (hs : (D.edgeStart a.val.1 = i ∧ D.edgeStart a.val.2 = j) ∨
      (D.edgeStart a.val.1 = j ∧ D.edgeStart a.val.2 = i)) :
    a = marked := by
  obtain hs | hs := hs
  · have h₁ := D.active_edge_start_injective hn hrot x hai hmi hs.1
    have h₂ := D.active_edge_start_injective hn hrot x haj hmj hs.2
    obtain hM | hM := hM
    · exact Subtype.ext (Prod.ext (h₁.trans hM.1.symm) (h₂.trans hM.2.symm))
    · exact congrArg Prod.fst (D.ordered_crossing_label_injective (e := false) (f := true)
        (h₁.trans hM.2.symm) (h₂.trans hM.1.symm))
  · have h₁ := D.active_edge_start_injective hn hrot x hai hmj hs.1
    have h₂ := D.active_edge_start_injective hn hrot x haj hmi hs.2
    obtain hM | hM := hM
    · exact congrArg Prod.fst (D.ordered_crossing_label_injective (e := false) (f := true)
        (h₁.trans hM.2.symm) (h₂.trans hM.1.symm))
    · exact Subtype.ext (Prod.ext (h₁.trans hM.1.symm) (h₂.trans hM.2.symm))

theorem PolygonCrossingEvent.unmarked_gauss_height_ne
    (P : CyclicPolygon (Fin n) Point3) (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (τ : ℝ)
    (hb : u τ ∉ badConfigurations γ n)
    (hoff : ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ n)
    (e : PolygonCrossingEvent P (fun t i => γ (u t i)) τ)
    (D : IndependentDeletion (Fin n) r) (hnext : D.next = P.next)
    (hrot : D.next = finRotate n) (hn : 5 ≤ n)
    (hl : D.label e.left = none) (hln : D.label (P.next e.left) = none)
    (hr : D.label e.right = none) (hrn : D.label (P.next e.right) = none)
    (p : ℝ → Fin n → Point3) (hp' : p = fun t i => γ (u t i))
    (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (hinj : Function.Injective (p τ))
    (g : GaussAxis (p τ) N) {marked a : DeletionGaussLabel D}
    (hM : (marked.val.1 = .inl e.left ∧ marked.val.2 = .inl e.right) ∨
      (marked.val.1 = .inl e.right ∧ marked.val.2 = .inl e.left))
    (hne : a ≠ marked)
    (hcross : (D.gaussMotion p hp N j hj).GeometricCrossing a τ) :
    (D.gaussMotion p hp N j hj).height a τ ≠ 0 := by
  subst p
  intro hh
  let S := D.gaussMotion (fun t i => γ (u t i)) hp N j hj
  have hda := (D.gaussPair_regular _ hp τ hinj N j hj g a).resolve_left
    (fun hd => S.not_geometricCrossing_of_disjoint hd hcross)
  obtain ⟨x,hlx,hrx⟩ := a.property.2.2
  have hprotected (i : Fin n) (h : D.label i = none) : D.removed x i = false := by
    simp [IndependentDeletion.removed,h]
  have hfive : 5 ≤ Fintype.card (Fin n) := by simpa using hn
  let Q := P.delete D hnext hfive x
  let q : ℝ → D.Retained x → Point3 := fun t i => γ (u t i.val)
  let ex := e.deleteProtected P γ u τ hb hoff D hnext hfive x
    (hprotected _ hl) (hprotected _ (hnext.symm ▸ hln))
    (hprotected _ hr) (hprotected _ (hnext.symm ▸ hrn))
  obtain ⟨hkeepL,hendL⟩ := D.active_edge_is_successor x a.val.1 hlx
  obtain ⟨hkeepR,hendR⟩ := D.active_edge_is_successor x a.val.2 hrx
  let k : D.Retained x := ⟨D.edgeStart a.val.1,hkeepL⟩
  let l : D.Retained x := ⟨D.edgeStart a.val.2,hkeepR⟩
  have hk : (Q.next k).val = D.edgeEnd a.val.1 := hendL
  have hz : (Q.next l).val = D.edgeEnd a.val.2 := hendR
  have hq (s t : Fin 4) (hst : s ≠ t) :
      D.pairVertices a.val.1 a.val.2 s ≠ D.pairVertices a.val.1 a.val.2 t := a.property.2.1.ne hst
  have hkl : (Q.withPoints (q τ)).Nonadjacent k l := by
    refine ⟨fun h => hq 0 2 (by decide) (congrArg Subtype.val h),?_,?_⟩
    · intro h
      have he := congrArg Subtype.val h
      exact hq 1 2 (by decide) (hk.symm.trans he)
    · intro h
      have he := congrArg Subtype.val h
      exact hq 3 0 (by decide) (hz.symm.trans he)
  have hcol : (Q.withPoints (q τ)).EdgeCollision k l := by
    let s := S.position (a,false) τ
    let t := S.position (a,true) τ
    have he := AxialCross.coordinates N _ _ _ _ hda.1
    change edgePoint (q τ k) (γ (u τ (D.edgeEnd a.val.1))) s =
      edgePoint (q τ l) (γ (u τ (D.edgeEnd a.val.2))) t + S.height a τ • N at he
    change S.height a τ = 0 at hh
    rw [hh,zero_smul,add_zero,← hk,← hz] at he
    have hline (i : D.Retained x) (w : ℝ) (hw : w ∈ Ioo 0 1) :
        edgePoint (q τ i) (q τ (Q.next i)) w ∈ segment ℝ (q τ i) (q τ (Q.next i)) := by
      simpa [AffineMap.lineMap_apply_module',edgePoint,add_comm] using
        lineMap_mem_segment ℝ (q τ i) (q τ (Q.next i)) ⟨hw.1.le,hw.2.le⟩
    refine ⟨edgePoint (q τ k) (q τ (Q.next k)) s,hline k s hda.2.1,?_⟩
    exact he.symm ▸ hline l t hda.2.2
  have hm := ex.uniqueEdges k l hkl hcol
  apply hne
  apply D.eq_marked_of_active_starts hn hrot hlx hrx
    (D.protected_original_active hl (hnext.symm ▸ hln) x)
    (D.protected_original_active hr (hnext.symm ▸ hrn) x) hM
  rcases hm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₂⟩
  · exact Or.inr ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₂⟩

/-- The geometric hypotheses of a regular axial diagram, expressed on
the full candidate pool. Off the spatial wall each present crossing also
has nonzero height because its four vertices are spatially independent. -/
def IndependentDeletion.RegularGaussSlice (D : IndependentDeletion (Fin n) r)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ) : Prop :=
  let S := D.gaussMotion p hp N j hj
  (∀ q : Fin 3 → Fin n, Function.Injective q → triangleAxis (p t) q N ≠ 0) ∧
  (∀ a, S.GeometricCrossing a t → S.det a t ≠ 0 ∧ S.Interior a t) ∧
  (∀ a b : DeletionGaussLabel D × Bool, S.GeometricCrossing a.1 t →
    S.GeometricCrossing b.1 t → S.edge a = S.edge b → a ≠ b → S.position a t ≠ S.position b t)

/-- An actual analytic polygon wall supplies compatible projected diagrams
for every independent deletion preserving the crossing's four vertices. -/
theorem PolygonCrossingEvent.exists_deletion_gauss
    (P : CyclicPolygon (Fin n) Point3) (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (τ : ℝ)
    (hp : ∀ i, Continuous (fun t => γ (u t i)))
    (hinj : Function.Injective (fun i => γ (u τ i)))
    (hb : u τ ∉ badConfigurations γ n)
    (hoff : ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ n)
    (e : PolygonCrossingEvent P (fun t i => γ (u t i)) τ)
    (D : IndependentDeletion (Fin n) r) (hnext : D.next = P.next)
    (hrot : D.next = finRotate n) (hn : 5 ≤ n)
    (hl : D.label e.left = none) (hln : D.label (P.next e.left) = none)
    (hr : D.label e.right = none) (hrn : D.label (P.next e.right) = none) :
    ∃ (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (U : Set ℝ), U ∈ 𝓝 τ ∧
      (∀ t ∈ U, D.RegularGaussSlice (fun t i => γ (u t i)) hp N j hj t) ∧
      ∃ marked : DeletionGaussLabel D,
      ((marked.val.1 = .inl e.left ∧ marked.val.2 = .inl e.right) ∨
        (marked.val.1 = .inl e.right ∧ marked.val.2 = .inl e.left)) ∧
      ∀ t ∈ U, ∀ w ∈ U, ∃ C : DiagramCrossing r (DeletionGaussLabel D), C.marked = marked ∧
        let S := D.gaussMotion (fun t i => γ (u t i)) hp N j hj
        (∀ x, S.Represents D.gaussPool t x (C.plus.diagram x)) ∧
        (∀ x, S.Represents D.gaussPool w x (C.minus.diagram x)) := by
  classical
  let p := fun t i => γ (u t i)
  obtain ⟨N,g⟩ := exists_gaussAxis (p τ) hinj
    (off_bad_triple_normal_ne_zero γ (u τ) hb)
  obtain ⟨j,hj⟩ : ∃ j, N j ≠ 0 := by
    by_contra! h
    exact g.nonzero (funext h)
  obtain ⟨marked,hM⟩ := D.exists_marked_gaussLabel (P.withPoints (p τ)) hnext
    e.nonadjacent hl hln hr hrn
  have hwall (q₁ q₂ : Fin 4 → Fin n) (hq₁ : Function.Injective q₁) (hq₂ : Function.Injective q₂)
      (h₁ : edgePairVolume (p τ) q₁ = 0) (h₂ : edgePairVolume (p τ) q₂ = 0) :
      range q₁ = range q₂ := by
    have h (q : Fin 4 → Fin n) : edgePairVolume (p τ) q = -configurationVolume γ q (u τ) :=
      crossing_height_volume _ _ _ _
    rw [h,neg_eq_zero] at h₁ h₂
    exact off_bad_unique_geometric_wall γ (u τ) hb q₁ q₂ hq₁ hq₂ h₁ h₂
  have hpL (i : Fin n) (hi : D.label i = none) (hi' : D.label (P.next i) = none) :
      D.edgeControl (.inl i) = none := D.protected_edge_control i hi (hnext.symm ▸ hi')
  have hL : D.gaussPool.control (D.gaussPool.left marked) = none := by
    change D.edgeControl marked.val.1 = none
    rcases hM with h | h
    · rw [h.1]; exact hpL _ hl hln
    · rw [h.1]; exact hpL _ hr hrn
  have hR : D.gaussPool.control (D.gaussPool.right marked) = none := by
    change D.edgeControl marked.val.2 = none
    rcases hM with h | h
    · rw [h.2]; exact hpL _ hr hrn
    · rw [h.2]; exact hpL _ hl hln
  let S := D.gaussMotion p hp N j hj
  have hpair := D.gaussPair_regular p hp τ hinj N j hj g
  have horder := D.gaussEndpoint_order_separates hn hrot p hp τ hinj N j hj g hwall
  obtain ⟨U,hU,hTemplates⟩ := S.exists_compatible_deletion_diagrams D.gaussPool marked hL hR
    hpair horder
    (fun a ha hcross => e.unmarked_gauss_height_ne P γ u τ hb hoff D hnext hrot hn hl hln
      hr hrn p rfl hp N j hj hinj g hM ha hcross)
  have htri : ∀ᶠ t in 𝓝 τ, ∀ q : Fin 3 → Fin n,
      Function.Injective q → triangleAxis (p t) q N ≠ 0 := by
    apply eventually_all.mpr
    intro q
    by_cases hq : Function.Injective q
    · have hc : Continuous (fun t => triangleAxis (p t) q N) :=
        continuous_scalarTriple ((hp _).sub (hp _)) ((hp _).sub (hp _)) continuous_const
      exact (hc.continuousAt.eventually_ne (g.triangles q hq)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hq h).elim)
  have hreg : ∀ᶠ t in 𝓝 τ, D.RegularGaussSlice p hp N j hj t := by
    filter_upwards [htri,S.eventually_interiors hpair,S.eventually_endpoints_separate hpair horder]
      with t ht hi ho
    exact ⟨ht,hi,ho⟩
  let V := U ∩ {t | D.RegularGaussSlice p hp N j hj t}
  exact ⟨N,j,hj,V,inter_mem hU hreg,fun _ h => h.2,marked,hM,
    fun t ht w hw => hTemplates t ht.1 w hw.1⟩

end
end KnotRemanence
