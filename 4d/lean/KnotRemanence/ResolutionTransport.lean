module
public import KnotRemanence.ResolutionCutoff

@[expose] public section
namespace KnotRemanence
variable {K L S T G : Type*} [AddCommGroup G] {d : ℕ}

/-- A change of knot model transports finite type order if every source
resolution cube closes to a target cube, up to a relation preserving v. -/
theorem hasOrder_transport (R : ResolutionSystem K S d) (Q : ResolutionSystem L T d)
    (close : L → K) (rel : K → K → Prop) (v : K → G)
    (hinv : ∀ x y, rel x y → v x = v y)
    (hfaces : ∀ t, ∃ s, ∀ b, rel (close (Q.resolve t b)) (R.resolve s b))
    (hv : HasOrder R v) : HasOrder Q (v ∘ close) := by
  intro t
  obtain ⟨s,hs⟩ := hfaces t
  have he : (fun b => (v ∘ close) (Q.resolve t b)) =
      (fun b => v (R.resolve s b)) := by
    funext b
    exact hinv _ _ (hs b)
  rw [he]
  exact hv s

theorem normalized_transport (R : ResolutionSystem K S d) (Q : ResolutionSystem L T d)
    (close : L → K) (v : K → G)
    (hunknot : v (close Q.unknot) = v R.unknot)
    (hv : IsNormalized R v) : IsNormalized Q (v ∘ close) :=
  hunknot.trans hv

/-- Compatible cubes induce a homomorphism on universal finite type groups.
Here the geometric relation needs to preserve only the universal target value. -/
noncomputable def universalResolutionTransport
    (R : ResolutionSystem K S d) (Q : ResolutionSystem L T d)
    (close : L → K) (rel : K → K → Prop)
    (hinv : ∀ x y, rel x y → universalValue R x = universalValue R y)
    (hfaces : ∀ t, ∃ s, ∀ b, rel (close (Q.resolve t b)) (R.resolve s b))
    (hunknot : rel (close Q.unknot) R.unknot) :
    UniversalGroup Q →+ UniversalGroup R :=
  factorInvariant Q (universalValue R ∘ close)
    (hasOrder_transport R Q close rel _ hinv hfaces (universalValue_hasOrder R))
    (normalized_transport R Q close _ (hinv _ _ hunknot) (universalValue_normalized R))

theorem universalResolutionTransport_apply
    (R : ResolutionSystem K S d) (Q : ResolutionSystem L T d)
    (close : L → K) (rel : K → K → Prop)
    (hinv : ∀ x y, rel x y → universalValue R x = universalValue R y)
    (hfaces : ∀ t, ∃ s, ∀ b, rel (close (Q.resolve t b)) (R.resolve s b))
    (hunknot : rel (close Q.unknot) R.unknot) (k : L) :
    universalResolutionTransport R Q close rel hinv hfaces hunknot (universalValue Q k) =
      universalValue R (close k) := by
  exact factorInvariant_apply _ _ _ _ _

/-- All higher singular extensions vanish after a compatible model change.
Each suffix face may close to its own target singular knot. -/
theorem higher_resolution_transport (R : ResolutionSystem K S d)
    (close : L → K) (rel : K → K → Prop) (v : K → G)
    (hinv : ∀ x y, rel x y → v x = v y) (hv : HasOrder R v)
    (m : ℕ) (f : Cube ((d+1)+m) → L)
    (hfaces : ∀ x, ∃ s, ∀ y,
      rel (close (f (joinResolutionCubes m (d+1) x y))) (R.resolve s y)) :
    altSum ((d+1)+m) (fun b => v (close (f b))) = 0 := by
  rw [altSum_joinResolutionCubes]
  have he : (fun x => altSum (d+1)
      (fun y => v (close (f (joinResolutionCubes m (d+1) x y))))) = (fun _ => (0 : G)) := by
    funext x
    obtain ⟨s,hs⟩ := hfaces x
    have hfun : (fun y => v (close (f (joinResolutionCubes m (d+1) x y)))) =
        (fun y => v (R.resolve s y)) := by
      funext y
      exact hinv _ _ (hs y)
    rw [hfun]
    exact hv s
  rw [he,altSum_zero]
end KnotRemanence
