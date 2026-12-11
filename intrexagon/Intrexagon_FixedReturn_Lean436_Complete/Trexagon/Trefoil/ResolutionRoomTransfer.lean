import TrexagonCompat
import Trefoil.LocalSmoothingReplacement

namespace Trefoil.Tangle
open Set Metric Topology
noncomputable section

structure BandedDiagram (n : ℕ) where
  exterior : Set Space
  room : Fin n → Set Space
  solid : Fin n → Set Space
  opened : ∀ j, IsOpen (room j)
  contained : ∀ j, room j ⊆ solid j
  apart : Pairwise (fun j k => Disjoint (solid j) (solid k))
  band : Fin n → Bool → Time × Time → Space
  embeds : ∀ j b, IsEmbedding (band j b)
  bandIn : ∀ j b p, band j b p ∈ solid j
  offRoom : ∀ j b p, band j b p ∉ room j → p.1 = 0 ∨ p.1 = 1
  ends : ∀ j b c p, p.1 = 0 ∨ p.1 = 1 → band j b p = band j c p
  exteriorOff : ∀ j, Disjoint exterior (room j)

namespace BandedDiagram
variable {n : ℕ} (D : BandedDiagram n)

private noncomputable def railIndex (b : Bool) : Time := if b then 1 else 0

noncomputable def rails (j : Fin n) (b : Bool) (p : Bool × Time) : Space :=
  D.band j b (p.2, railIndex p.1)

theorem rails_embedded (j : Fin n) (b : Bool) : IsEmbedding (D.rails j b) := by
  have cont : Continuous railIndex := continuous_of_discreteTopology
  have ind : Function.Injective railIndex := by
    intro x y h
    cases x <;> cases y <;> simp_all [railIndex]
  apply (D.embeds j b).comp
  exact ((continuous_snd.prodMk (cont.comp continuous_fst)).isClosedEmbedding
    (fun x y h => Prod.ext (ind (congrArg Prod.snd h)) (congrArg Prod.fst h))).isEmbedding

noncomputable def resolve (u : Fin n → Bool) : Set Space := D.exterior ∪ ⋃ j, range (D.rails j (u j))

noncomputable def surgery (j : Fin n) (u : Fin n → Bool) : Set Space :=
  bandSmoothing (D.band j (u j)) (D.resolve u)

noncomputable def caps (i : Fin n) := D.band i false '' {p : Time × Time | p.1=0 ∨ p.1=1}

private theorem caps_eq (i : Fin n) (b : Bool) :
    D.band i b '' {p : Time × Time | p.1=0 ∨ p.1=1} = D.caps i :=
  image_congr (fun p h => D.ends i b false p h)

theorem surgery_formula (i : Fin n) (u : Fin n → Bool) :
    D.surgery i u = (D.exterior ∪ D.caps i) ∪ ⋃ (j : Fin n) (_ : j ≠ i), range (D.rails j (u j)) := by
  change (D.resolve u \ range (D.band i (u i))) ∪ _ = _
  rw [D.caps_eq]
  ext x
  constructor
  · rintro (⟨he | rest,off⟩ | cap)
    · exact .inl (.inl he)
    · obtain ⟨j,p,rfl⟩ := mem_iUnion.mp rest
      by_cases e : j=i
      · subst j
        exact (off ⟨_,rfl⟩).elim
      · exact .inr (mem_iUnion₂.mpr ⟨j,e,mem_range_self p⟩)
    · exact .inl (.inr cap)
  · rintro ((ex | cap) | other)
    · by_cases active : x ∈ range (D.band i (u i))
      · obtain ⟨p,rfl⟩ := active
        exact .inr ((D.caps_eq i (u i)) ▸ mem_image_of_mem _ (D.offRoom i _ p (disjoint_left.mp (D.exteriorOff i) ex)))
      · exact .inl ⟨.inl ex,active⟩
    · exact .inr cap
    · obtain ⟨j,ne,p,rfl⟩ := mem_iUnion₂.mp other
      refine .inl ⟨.inr (mem_iUnion.mpr ⟨j,mem_range_self p⟩),?_⟩
      rintro ⟨q,hq⟩
      exact disjoint_left.mp (D.apart ne) (D.bandIn j _ _) (hq ▸ D.bandIn i _ q)

theorem common_surgery (i : Fin n) {u v : Fin n → Bool} (off : ∀ j, j ≠ i → u j = v j) :
    D.surgery i u = D.surgery i v := by
  rw [D.surgery_formula,D.surgery_formula]
  congr 1
  exact iUnion₂_congr (fun j h => by rw [off j h])

theorem spectator_traces (i j : Fin n) (ne : j ≠ i) (u : Fin n → Bool) :
    range (D.rails j (u j)) ⊆ D.surgery i u ∧
    D.surgery i u ∩ D.room j ⊆ range (D.rails j (u j)) ∧
    Disjoint (D.room j) (range (D.band i (u i))) := by
  have dis (k : Fin n) (other : k ≠ j) (b : Bool) (p : Time × Time) : D.band k b p ∉ D.room j :=
    fun inside => disjoint_left.mp (D.apart other) (D.bandIn k b p) (D.contained j inside)
  rw [D.surgery_formula]
  refine ⟨fun _ h => .inr (mem_iUnion₂.mpr ⟨j,ne,h⟩),?_,?_⟩
  · rintro x ⟨(ext | ⟨p,_,rfl⟩) | spec,inside⟩
    · exact (disjoint_left.mp (D.exteriorOff j) ext inside).elim
    · exact (dis i ne.symm false p inside).elim
    · obtain ⟨k,_,p,rfl⟩ := mem_iUnion₂.mp spec
      by_cases e : k=j
      · subst k
        exact mem_range_self p
      · exact (dis k e _ _ inside).elim
  · apply disjoint_left.mpr
    rintro x hx ⟨p,rfl⟩
    exact dis i ne.symm _ p hx

private theorem rails_local (j : Fin n) (b c : Bool) (p : Bool × Time) :
    D.rails j c p = D.rails j b p ∨ (D.rails j b p ∈ D.room j ∧ D.rails j c p ∈ D.room j) := by
  by_cases same : D.rails j c p = D.rails j b p
  · exact .inl same
  · exact .inr ⟨by
      by_contra out
      exact same (D.ends j c b _ (D.offRoom j b _ out)), by
      by_contra out
      exact same (D.ends j c b _ (D.offRoom j c _ out))⟩

private theorem off_changed_room (i j : Fin n) {u v : Fin n → Bool}
    (off : ∀ k, k ≠ j → u k = v k) {x : Space} (hx : x ∉ D.room j) :
    x ∈ D.surgery i u ↔ x ∈ D.surgery i v := by
  rw [D.surgery_formula,D.surgery_formula]
  apply or_congr_right
  have carry (s t : Fin n → Bool) (same : ∀ k, k ≠ j → s k = t k)
      (h : x ∈ ⋃ (k : Fin n) (_ : k ≠ i), range (D.rails k (s k))) :
      x ∈ ⋃ (k : Fin n) (_ : k ≠ i), range (D.rails k (t k)) := by
    obtain ⟨k,ki,p,hp⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨k,ki,p,?_⟩
    by_cases kj : k=j
    · subst k
      exact ((D.rails_local j (s j) (t j) p).resolve_right
        (fun inside => hx (hp ▸ inside.1))).trans hp
    · rwa [←same k kj]
  exact ⟨carry u v off,carry v u (fun k h => (off k h).symm)⟩

private theorem one_spectator {W : Space ≃ₜ Space} {r : ℝ} (i j : Fin n) (ne : j ≠ i)
    {u v : Fin n → Bool} (off : ∀ k, k ≠ j → u k = v k)
    (side : MapsTo W (D.room j) (ball 0 r) ∨ MapsTo W (D.room j) (closedBall 0 r)ᶜ)
    (base : SeparatedSmoothing W r (D.surgery i u)) : SeparatedSmoothing W r (D.surgery i v) := by
  obtain ⟨old,cover,_⟩ := D.spectator_traces i j ne u
  obtain ⟨new,exhaust,_⟩ := D.spectator_traces i j ne v
  apply base.replace_in_room (D.opened j) _ _ (D.rails_embedded j (u j)) (D.rails_embedded j (v j))
    (D.rails_local j _ _) old cover _ side
  ext x
  constructor
  · intro h
    by_cases inside : x ∈ D.room j
    · exact .inr (exhaust ⟨h,inside⟩)
    · exact .inl ⟨(D.off_changed_room i j off inside).mpr h,inside⟩
  · rintro (⟨h,out⟩|h)
    · exact (D.off_changed_room i j off out).mp h
    · exact new h

theorem transfer {W : Space ≃ₜ Space} {r : ℝ} (i : Fin n) (w u : Fin n → Bool)
    (base : SeparatedSmoothing W r (D.surgery i w))
    (side : ∀ j, j ≠ i → w j ≠ u j →
      MapsTo W (D.room j) (ball 0 r) ∨ MapsTo W (D.room j) (closedBall 0 r)ᶜ) :
    SeparatedSmoothing W r (D.surgery i u) := by
  classical
  let bits (I : Finset (Fin n)) (k : Fin n) := if k ∈ I then u k else w k
  have steps (I : Finset (Fin n)) : SeparatedSmoothing W r (D.surgery i (bits I)) := by
    induction I using Finset.induction_on with
    | empty => simpa [bits] using! base
    | @insert j I fresh ih =>
      have off (k : Fin n) (different : k ≠ j) : bits I k = bits (insert j I) k := by
        simp [bits,different]
      by_cases active : j = i
      · subst j
        rw [←D.common_surgery i off]
        exact ih
      by_cases same : w j = u j
      · have eq : bits I = bits (insert j I) := by
          funext k
          by_cases kj : k=j
          · subst k
            simp [bits,fresh,same]
          · exact off k kj
        rwa [←eq]
      exact D.one_spectator i j active off (side j active same) ih
  simpa [bits] using! steps Finset.univ

end BandedDiagram
end
end Trefoil.Tangle
