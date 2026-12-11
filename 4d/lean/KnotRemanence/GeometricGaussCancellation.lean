module

public import KnotRemanence.DeletionGaussCompleteness
public import KnotRemanence.GPVCompression

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

noncomputable local instance {n r : ℕ} (D : IndependentDeletion (Fin n) r) :
    Fintype (DeletionGaussLabel D) := Fintype.ofFinite _

/-- At a numbered crossing, the verified projected diagrams discharge
the entire diagram-compatibility premise of cancellation. Only the
invariant's bounded formula on these projected polygons is required. -/
theorem PolygonCrossingEvent.protected_jump_of_shape_formula {G : Type*} [AddCommGroup G]
    (a b d : ℕ) (hd : 1 ≤ d) (hn : 4*d+1 ≤ a+b+4)
    (P : CyclicPolygon (Fin (a+b+4)) Point3)
    (hnext : P.next = finRotate (a+b+4)) (γ : ℝ → Point3) (u : ℝ → Fin (a+b+4) → ℝ)
    (τ : ℝ) (hp : ∀ i, Continuous (fun t => γ (u t i)))
    (hinj : Function.Injective (fun i => γ (u τ i)))
    (hb : u τ ∉ badConfigurations γ (a+b+4))
    (hoff : ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ (a+b+4))
    (e : PolygonCrossingEvent P (fun t i => γ (u t i)) τ)
    (hl : e.left.val = 0) (hr : e.right.val = a+2)
    (v : Set Point3 → G) (weight : ArrowShape → G)
    (formula : ∀ (N : Point3) (j : Fin 3) (hj : N j ≠ 0) t
        (ht : u t ∉ coplanarityWalls γ (a+b+4)) (x : Cube (deletionCount a b))
        (B : DiagramData (DeletionGaussLabel (protectedDeletion a b))),
      ((protectedDeletion a b).gaussMotion (fun t i => γ (u t i)) hp N j hj).Represents
        (protectedDeletion a b).gaussPool t x B →
      v (protectedPolygon (P.withPoints (fun i => γ (u t i))) hnext (by omega) x).trace =
        shapeValue weight d B)
    (small : ∀ (I : Type) [Fintype I] (Q : CyclicPolygon I Point3),
      (∀ i, Q.point i ∈ range γ) → Q.HasSimpleEdges → Q.vertexCount < a+b+4 → v Q.trace = 0) :
    ∃ U ∈ 𝓝 τ, ∀ t ∈ U, ∀ w ∈ U, t ≠ τ → w ≠ τ →
      v (P.withPoints (fun i => γ (u t i))).trace =
        v (P.withPoints (fun i => γ (u w i))).trace := by
  let D := protectedDeletion a b
  have hD : D.next = finRotate (a+b+4) := rfl
  have hDL : D.label e.left = none := protectedDeletion_label_none _ _ _ (Or.inl hl)
  have hDR : D.label e.right = none :=
    protectedDeletion_label_none _ _ _ (Or.inr (Or.inr (Or.inl hr)))
  have hDL' : D.label (P.next e.left) = none := by
    apply protectedDeletion_label_none
    right; left
    rw [hnext,coe_finRotate]
    split
    · have h := congrArg Fin.val ‹e.left = Fin.last _›
      simp only [Fin.val_last] at h
      omega
    · omega
  have hDR' : D.label (P.next e.right) = none := by
    apply protectedDeletion_label_none
    right; right; right
    rw [hnext,coe_finRotate]
    split
    · have h := congrArg Fin.val ‹e.right = Fin.last _›
      simp only [Fin.val_last] at h
      omega
    · omega
  obtain ⟨N,j,hj,U,hU,_,marked,_,hC⟩ := e.exists_deletion_gauss P γ u τ hp hinj hb hoff D
    (hD.trans hnext.symm) hD (by omega) hDL hDL' hDR hDR'
  let V := U ∩ {t | t ≠ τ → u t ∉ coplanarityWalls γ (a+b+4)}
  refine ⟨V,inter_mem hU hoff,?_⟩
  intro t ht w hw hτt hτw
  obtain ⟨C,_,hpr,hqr⟩ := hC t ht.1 w hw.1
  have hgp (k : ℝ) (hk : u k ∉ coplanarityWalls γ (a+b+4)) :
      VertexGeneralPosition (fun i => γ (u k i)) :=
    vertexGeneralPosition_of_off_walls γ (u k) (by omega) hk
  apply protected_polygon_jump_zero a b d hd hn γ v
    (P.withPoints (fun i => γ (u t i))) (P.withPoints (fun i => γ (u w i)))
    hnext hnext (hgp t (ht.2 hτt)) (hgp w (hw.2 hτw))
    (fun i => ⟨u t i,rfl⟩) (fun i => ⟨u w i,rfl⟩) C
    (fun _ z => weight z.arrowShape) (boundedSelections _ d)
    (fun _ hs => mem_boundedSelections.mp hs) _ _ small
  · intro x
    exact (formula N j hj t (ht.2 hτt) x _ (hpr x)).trans
      (gaussValue_shape_formula weight _ d).symm
  · intro x
    exact (formula N j hj w (hw.2 hτw) x _ (hqr x)).trans
      (gaussValue_shape_formula weight _ d).symm

end
end KnotRemanence
