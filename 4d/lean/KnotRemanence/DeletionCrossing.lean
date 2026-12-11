module

public import KnotRemanence.PolygonEvent

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

/-- A deletion state with both endpoints retained leaves the original edge intact. -/
theorem CyclicPolygon.delete_protected_successor {I E : Type*} [Fintype I] {r : ℕ}
    (P : CyclicPolygon I E) (D : IndependentDeletion I r) (hnext : D.next = P.next)
    (hn : 5 ≤ Fintype.card I) (x : Cube r) (i : D.Retained x)
    (hi : D.removed x (P.next i.val) = false) :
    ((P.delete D hnext hn x).next i).val = P.next i.val := by
  change D.nextIndex x i.val = _
  simp [IndependentDeletion.nextIndex,hnext,hi]

/-- A generic crossing is realized by the same two edges, same projected
intersection, and same signed height in every deletion state which keeps the
four endpoints. Other retained edges cannot make a concurrent crossing. -/
def PolygonCrossingEvent.deleteProtected {n r : ℕ} (P : CyclicPolygon (Fin n) Point3)
    (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (τ : ℝ)
    (hb : u τ ∉ badConfigurations γ n)
    (hoff : ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ n)
    (e : PolygonCrossingEvent P (fun t i => γ (u t i)) τ)
    (D : IndependentDeletion (Fin n) r) (hnext : D.next = P.next)
    (hn : 5 ≤ Fintype.card (Fin n)) (x : Cube r)
    (keepL : D.removed x e.left = false) (keepLn : D.removed x (P.next e.left) = false)
    (keepR : D.removed x e.right = false) (keepRn : D.removed x (P.next e.right) = false) :
    PolygonCrossingEvent (P.delete D hnext hn x) (fun t i => γ (u t i.val)) τ := by
  let Q := P.delete D hnext hn x
  let Qτ := Q.withPoints (fun i => γ (u τ i.val))
  let i : D.Retained x := ⟨e.left,keepL⟩
  let j : D.Retained x := ⟨e.right,keepR⟩
  have hi : (Q.next i).val = P.next e.left := P.delete_protected_successor D hnext hn x i keepLn
  have hj : (Q.next j).val = P.next e.right := P.delete_protected_successor D hnext hn x j keepRn
  have hqij : Qτ.Nonadjacent i j := by
    refine ⟨fun h => e.nonadjacent.1 (congrArg Subtype.val h), ?_, ?_⟩
    · intro h
      have he : (Q.next i).val = e.right := congrArg Subtype.val h
      exact e.nonadjacent.2.1 (hi.symm.trans he)
    · intro h
      have he : (Q.next j).val = e.left := congrArg Subtype.val h
      exact e.nonadjacent.2.2 (hj.symm.trans he)
  have hcol : Qτ.EdgeCollision i j := by
    obtain ⟨z,h₁,h₂⟩ := e.collision
    refine ⟨z,?_,?_⟩
    · change z ∈ segment ℝ (γ (u τ e.left)) (γ (u τ (Q.next i).val))
      rw [hi]
      exact h₁
    · change z ∈ segment ℝ (γ (u τ e.right)) (γ (u τ (Q.next j).val))
      rw [hj]
      exact h₂
  refine { left := i
           right := j
           nonadjacent := hqij
           collision := hcol
           uniqueEdges := ?_
           transverseDirections := ?_
           normal := e.normal
           normal_ne := e.normal_ne
           normal_eq_cross := ?_
           leftPosition := e.leftPosition
           rightPosition := e.rightPosition
           height := e.height
           slope := e.slope
           slope_ne := e.slope_ne
           height_zero := e.height_zero
           localModel := ?_
           changesSign := e.changesSign
           regularNearby := ?_ }
  · intro k l hkl hcollision
    have htr : ∀ q : Fin 3 → D.Retained x, Function.Injective q →
        AffineIndependent ℝ (Qτ.point ∘ q) := fun q hq =>
      off_bad_affineIndependent_triples γ (u τ) hb (Subtype.val ∘ q)
        (Subtype.val_injective.comp hq)
    apply Qτ.collision_pair_of_support_eq htr hqij hkl hcol hcollision
    let q : Fin 4 → Fin n := Subtype.val ∘ ![k,Q.next k,l,Q.next l]
    let q₀ : Fin 4 → Fin n := Subtype.val ∘ ![i,Q.next i,j,Q.next j]
    have hvol (k l : D.Retained x) (hh : Qτ.EdgeCollision k l) :
        configurationVolume γ (Subtype.val ∘ ![k,Q.next k,l,Q.next l]) (u τ) = 0 := by
      obtain ⟨z,h₁,h₂⟩ := hh
      have hh := intersecting_edges_zero_volume (Qτ.point ∘ ![k,Q.next k,l,Q.next l]) z
        h₁ h₂
      exact hh
    have hR : range q = range q₀ :=
      off_bad_unique_geometric_wall γ (u τ) hb q q₀
        (Subtype.val_injective.comp (Qτ.nonadjacent_indices_injective hkl))
        (Subtype.val_injective.comp (Qτ.nonadjacent_indices_injective hqij))
        (hvol k l hcollision) (hvol i j hcol)
    apply Subtype.val_injective.image_injective
    rw [← range_comp,← range_comp]
    exact hR
  · change crossProduct (γ (u τ (Q.next i).val)-γ (u τ e.left))
      (γ (u τ (Q.next j).val)-γ (u τ e.right)) ≠ 0
    rw [hi,hj]
    exact e.transverseDirections
  · change e.normal = crossProduct (γ (u τ (Q.next i).val)-γ (u τ e.left))
      (γ (u τ (Q.next j).val)-γ (u τ e.right))
    rw [hi,hj]
    exact e.normal_eq_cross
  · filter_upwards [e.localModel] with t ht
    refine ⟨ht.1,ht.2.1,?_⟩
    change γ (u t e.left) + e.leftPosition t •
        (γ (u t (Q.next i).val)-γ (u t e.left)) =
      γ (u t e.right) + e.rightPosition t •
        (γ (u t (Q.next j).val)-γ (u t e.right)) + e.height t • e.normal
    rw [hi,hj]
    exact ht.2.2
  · filter_upwards [hoff] with t ht hne
    apply (Q.withPoints (fun i => γ (u t i.val))).simple_edges_of_general_position
    have hfour : 4 ≤ n := by simp at hn; omega
    exact (vertexGeneralPosition_of_off_walls γ (u t) hfour (ht hne)).restrict
      Subtype.val Subtype.val_injective

end
end KnotRemanence
