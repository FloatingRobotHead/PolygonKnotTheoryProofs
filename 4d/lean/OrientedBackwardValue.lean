import BackwardResolutionValue
import CrossingInput
namespace KnotRemanence.Oriented.BackwardValue

open GPVPositionedWord GPVPositionedWord.BackwardSplit
noncomputable section

/-- A closed marked cube together with the comparison between the geometric
height convention and positive crossing sign on each marked coordinate. -/
def signedSystem (d : ℕ) :
    ResolutionSystem Curve (ClosedCrossingCube (d+1) × Cube (d+1)) d :=
  ⟨unknot,fun p b => resolved p.1 (fun i => Bool.xor (b i) (p.2 i))⟩

theorem signedSystem_order {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G)
    (h : HasOrder (system d) v) : HasOrder (signedSystem d) v := by
  rintro ⟨C,mask⟩
  exact (EndpointAudit.altSum_flip_zero_iff (d+1) mask (fun b => v (resolved C b))).mpr (h C)

/-- For the centered invariant used by the manuscript, evaluate the
chosen backward-arrow branch by resolving all its singular chords. At a
full chord budget a geometric closure witness must match the individual
corners to one closed marked cube, up to oriented knot type. Each axis
may have either crossing-sign convention. -/
theorem centered_backward_value {G : Type*} [AddCommGroup G] {d : ℕ}
    (v : Curve → G) (inv : Invariant v) (ord : HasOrder (system d) v)
    (W : GPVPositionedWord) (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) (hf : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n)
    (budget : W.chordLabels.card ≤ d) (all : Bool)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (close : MixedGauss W.ActiveLabel → Curve)
    (face : W.chordLabels.card = d → ∀ len,
      FitsOrderCube (signedSystem d) close SameOrientedType
        ((W.mixed sg).singularize (pivotLabel W ha)) len) :
    let value := extended (fun J => v J - v unknot)
    readArrowStep (wordValue W (value ∘ close)) d all pairing W ho sg a =
      wordValue W (value ∘ close) W sg := by
  have centered : Invariant (fun J => v J - v unknot) :=
    fun K J he ht => congrArg (fun z => z - v unknot) (inv K J he ht)
  exact actual_backward_from_closed_faces (signedSystem d) W ho sg ha hb hf budget all pairing
    close SameOrientedType _ (fun _ _ h => extended_same _ centered h)
    (signedSystem_order _ (extended_centered_hasOrder d v ord)) face

end
end KnotRemanence.Oriented.BackwardValue
