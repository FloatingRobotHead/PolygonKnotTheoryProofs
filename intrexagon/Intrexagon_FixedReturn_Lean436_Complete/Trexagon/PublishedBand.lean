import TrexagonCompat
import PLBandTheorem

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
noncomputable section

noncomputable def PiecewiseAffineBand (b : Time × Time → Space) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set (ℝ × ℝ)) (L : Fin n → (ℝ × ℝ) →ᵃ[ℝ] Space),
    (∀ i, Polyhedral (C i)) ∧
    (∀ p : Time × Time, ∃ i, (p.1.val,p.2.val) ∈ C i) ∧
    ∀ i (p : Time × Time), (p.1.val,p.2.val) ∈ C i → b p = L i (p.1.val,p.2.val)

noncomputable def surgeryOn (b : Time × Time → Space) (K : Bool → Set Space) : Set Space :=
  ((K false ∪ K true) \ range b) ∪ b '' {p | p.1=0 ∨ p.1=1}

noncomputable def PLBandUnknotTheorem : Prop :=
  ∀ (K : Bool → Set Space) (b : Time × Time → Space),
    (∀ e, SimplePolygon (K e)) → Disjoint (K false) (K true) →
    IsEmbedding b → PiecewiseAffineBand b →
    (∀ e p, b p ∈ K e ↔ p.2=face e) → PolyhedralSplit (K false) (K true) →
    PolyhedralDiskBoundary (surgeryOn b K) →
    ∃ D : Set CompactifiedSpace, Nonempty (ModelSphere ≃ₜ D) ∧ FlatSurfaceIn D ∧
      OpenSides D (inSpace '' K false) (inSpace '' K true) ∧ SingleProperArc (inSpace ∘ b) D

private noncomputable def sourceSquare (p : Time × Time) : Space := rectangle p.swap

private theorem embedded_sourceSquare : IsEmbedding sourceSquare := by
  have cont : Continuous sourceSquare := by
    change Continuous (fun p : Time × Time => packLinear (p.2.val,(p.1.val:ℂ)))
    exact packLinear.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))
  apply (cont.isClosedEmbedding ?_).isEmbedding
  intro p q eq
  have same : (p.2.val,(p.1.val:ℂ)) = (q.2.val,(q.1.val:ℂ)) := packLinear.injective eq
  exact Prod.ext (Subtype.ext (Complex.ofReal_injective (congrArg Prod.snd same)))
    (Subtype.ext (congrArg Prod.fst same))

private theorem pl_sourceSquare : PiecewiseAffineBand sourceSquare := by
  let L := plane.comp (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  exact ⟨1,fun _ => univ,fun _ => L.toAffineMap,fun _ => .univ,fun _ => ⟨0,mem_univ _⟩,
    fun _ _ _ => rfl⟩

private theorem same_surgery (K : Bool → Set Space) : surgeryOn sourceSquare K = squareBandSum K := by
  have r : range sourceSquare = range rectangle := by
    ext x
    constructor <;> rintro ⟨⟨u,v⟩,rfl⟩ <;> exact ⟨(v,u),rfl⟩
  have edges : sourceSquare '' {p | p.1=0 ∨ p.1=1} = rectangle '' {p | p.2=0 ∨ p.2=1} := by
    ext x
    constructor <;> rintro ⟨⟨u,v⟩,h,rfl⟩ <;> exact ⟨(v,u),h,rfl⟩
  simp only [surgeryOn,squareBandSum,r,edges]

private theorem unswap_crossing {D : Set CompactifiedSpace}
    (cross : SingleProperArc (inSpace ∘ sourceSquare) D) : SingleProperArc (inSpace ∘ rectangle) D := by
  obtain ⟨c,emb,entire,proper⟩ := cross
  let R := Homeomorph.prodComm Time Time
  refine ⟨R ∘ c,R.isEmbedding.comp emb,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨t,rfl⟩
      exact (show c t ∈ (inSpace ∘ sourceSquare) ⁻¹' D from entire ▸ mem_range_self t)
    · intro h
      have inOld : p.swap ∈ (inSpace ∘ sourceSquare) ⁻¹' D := h
      rw [←entire] at inOld
      obtain ⟨t,ht⟩ := inOld
      exact ⟨t,congrArg Prod.swap ht⟩
  · intro t
    change (0 < (c t).2 ∧ (c t).2 < 1 ∧ 0 < (c t).1 ∧ (c t).1 < 1) ↔ _
    rw [←proper t]
    tauto

theorem square_case_of_band_theorem (published : PLBandUnknotTheorem) : PLBandTheorem := by
  intro K hk apart attach split disk
  obtain ⟨D,shape,flat,sides,arc⟩ := published K sourceSquare hk apart
    embedded_sourceSquare pl_sourceSquare (fun e p => attach e p.swap) split ((same_surgery K).symm ▸ disk)
  exact ⟨D,shape,flat,sides,unswap_crossing arc⟩

noncomputable def MoiseTheorem : Prop :=
  ∀ (T : Space ≃ₜ Coordinates) (ε : Space → ℝ), Continuous ε → (∀ x, 0 < ε x) →
    ∃ V : Space ≃ₜ Coordinates, LocallyPL V ∧
      ∀ x, dist (coordinateMap.symm (V x)) (coordinateMap.symm (T x)) ≤ ε x

theorem constant_case_of_moise (moise : MoiseTheorem) : MoiseApproximation :=
  fun T ε pos => moise T (fun _ => ε) continuous_const (fun _ => pos)

end
end TrexagonTransfer.PlanarBand.Direct
