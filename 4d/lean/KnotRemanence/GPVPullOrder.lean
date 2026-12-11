module

public import KnotRemanence.GPVGapPlacement
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {A : Type*} [DecidableEq A]

/-- A positioned endpoint is specified by an old endpoint and a slot
inside its four-position block. -/
def chordPullAddress (a c : A) (e pairing remoteFirst : Bool)
    (i : (A ⊕ Fin 2) × Bool) : (A × Bool) × ℕ :=
  match i.1 with
  | .inl b => if (b,i.2) = (a,e) then ((c,false),3) else ((b,i.2),2)
  | .inr k => if i.2 != remoteFirst then ((a,!e),if k.val = 0 then 1 else 3)
    else ((c,true),if (k.val = 0) = (pairing = true) then 1 else 3)

theorem chordPullAddress_injective {a c : A} (hac : a ≠ c) (e pairing remoteFirst : Bool) :
    Function.Injective (chordPullAddress a c e pairing remoteFirst) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  cases i with
  | inl b =>
    cases j with
    | inl d =>
      by_cases hi : (b,f) = (a,e) <;> by_cases hj : (d,g) = (a,e)
      · have he := hi.trans hj.symm
        exact congrArg (Prod.map Sum.inl id) he
      · have hh := congrArg Prod.snd h
        simp [chordPullAddress,hi,hj] at hh
      · have hh := congrArg Prod.snd h
        simp [chordPullAddress,hi,hj] at hh
      · have hh := congrArg Prod.fst h
        simp [chordPullAddress,hi,hj] at hh
        simp [hh.1,hh.2]
    | inr k =>
      have hn : c ≠ a := hac.symm
      by_cases hi : (b,f) = (a,e)
      · cases g <;> cases remoteFirst <;>
          simp [chordPullAddress,hi,Prod.mk.injEq,hn] at h
      · have hh := congrArg Prod.snd h
        cases g <;> cases remoteFirst <;> fin_cases k <;> cases pairing <;>
          simp [chordPullAddress,hi] at hh
  | inr k =>
    cases j with
    | inl d =>
      have hn : c ≠ a := hac.symm
      by_cases hj : (d,g) = (a,e)
      · cases f <;> cases remoteFirst <;>
          simp [chordPullAddress,hj,Prod.mk.injEq,hac] at h
      · have hh := congrArg Prod.snd h
        cases f <;> cases remoteFirst <;> fin_cases k <;> cases pairing <;>
          simp [chordPullAddress,hj] at hh
    | inr l =>
      cases f <;> cases g <;> cases remoteFirst <;> cases pairing <;>
        fin_cases k <;> fin_cases l <;>
        simp [chordPullAddress,Prod.mk.injEq,hac,hac.symm] at h ⊢

theorem chordPullPosition_eq_address (pos : A × Bool → ℕ) (a c : A)
    (e pairing : Bool) (i : (A ⊕ Fin 2) × Bool) :
    let addr := chordPullAddress a c e pairing (decide (pos (a,!e) < pos (c,true))) i
    chordPullPosition pos a c e pairing i = 4 * pos addr.1 + addr.2 ∧ addr.2 < 4 := by
  rcases i with ⟨i,f⟩
  cases i <;> simp only [chordPullAddress,chordPullPosition] <;>
    split <;> simp only [Prod.fst,Prod.snd]
  all_goals constructor
  all_goals first | rfl | decide | split <;> decide

theorem chordPullAddress_old_label {a c : A} (e pairing remoteFirst : Bool)
    (i : (A ⊕ Fin 2) × Bool) (S : Set A) (ha : a ∈ S) (hc : c ∈ S)
    (hi : ∀ b, i.1 = .inl b → b ∈ S) :
    (chordPullAddress a c e pairing remoteFirst i).1.1 ∈ S := by
  rcases i with ⟨i,f⟩
  cases hi' : i <;> simp only [chordPullAddress] <;> split
  · exact hc
  · exact hi _ hi'
  · exact ha
  · exact hc

theorem chordPullPosition_injOn (pos : A × Bool → ℕ)
    {S : Set A} (hinj : Set.InjOn pos {i | i.1 ∈ S})
    {a c : A} (hac : a ≠ c) (ha : a ∈ S) (hc : c ∈ S)
    (e pairing : Bool) :
    Set.InjOn (chordPullPosition pos a c e pairing)
      {i | ∀ b, i.1 = .inl b → b ∈ S} := by
  intro i hi j hj hp
  let addr := chordPullAddress a c e pairing (decide (pos (a,!e) < pos (c,true)))
  have hi' := chordPullPosition_eq_address pos a c e pairing i
  have hj' := chordPullPosition_eq_address pos a c e pairing j
  change chordPullPosition pos a c e pairing i = 4 * pos (addr i).1 + (addr i).2 ∧
    (addr i).2 < 4 at hi'
  change chordPullPosition pos a c e pairing j = 4 * pos (addr j).1 + (addr j).2 ∧
    (addr j).2 < 4 at hj'
  have hab : pos (addr i).1 = pos (addr j).1 := by omega
  have hab' : (addr i).2 = (addr j).2 := by omega
  have he : (addr i).1 = (addr j).1 :=
    hinj (chordPullAddress_old_label _ _ _ i S ha hc hi)
      (chordPullAddress_old_label _ _ _ j S ha hc hj) hab
  exact chordPullAddress_injective hac _ _ _ (Prod.ext he hab')

theorem chordPullPosition_fresh_ordered (pos : A × Bool → ℕ) {a c : A}
    (e pairing : Bool) (k : Fin 2) (hne : pos (a,!e) ≠ pos (c,true)) :
    chordPullPosition pos a c e pairing (.inr k,false) <
      chordPullPosition pos a c e pairing (.inr k,true) := by
  simp only [chordPullPosition]
  by_cases h : pos (a,!e) < pos (c,true)
  · simp [h]
    split <;> split <;> omega
  · simp [h]
    split <;> split <;> omega

namespace GPVPositionedWord

theorem Ordered.separate {W : GPVPositionedWord} (hW : W.Ordered)
    {a : ℕ} (ha : a ∈ W.arrows) : a ∉ W.chordLabels := by
  intro hc
  have hmem := mem_inter.mpr ⟨ha,hc⟩
  simp [hW.1] at hmem

theorem Ordered.arrow_chord_positions_ne {W : GPVPositionedWord} (hW : W.Ordered)
    {a c : ℕ} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels) {f g : Bool} :
    W.pos (a,f) ≠ W.pos (c,g) := by
  intro h
  have hi : Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} := hW.2.1
  have he : a = c := congrArg Prod.fst
    (hi (x₁ := (a,f)) (x₂ := (c,g)) (Or.inl ha) (Or.inr hc) h)
  exact hW.separate ha (he.symm ▸ hc)

theorem Ordered.tail_remote_after {W : GPVPositionedWord} (hW : W.Ordered)
    {a c : ℕ} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (_he : W.pos (a,false) < W.pos (c,false))
    (hbetween : ∀ b, b ∈ W.arrows ∨ b ∈ W.chordLabels → ∀ f : Bool,
      ¬ (W.pos (a,false) < W.pos (b,f) ∧ W.pos (b,f) < W.pos (c,false))) :
    W.pos (c,false) < W.pos (a,true) := by
  have hends := hW.2.2 a (Or.inl ha)
  have hnone := hbetween a (Or.inl ha) true
  have hne := hW.arrow_chord_positions_ne (f := true) (g := false) ha hc
  omega

theorem pull_ordered (W : GPVPositionedWord) (ho : W.Ordered)
    {a c u v : ℕ} {e pairing : Bool} {t : Finset ℕ}
    (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hu : u ∉ W.arrows ∪ W.chordLabels) (hv : v ∉ W.arrows ∪ W.chordLabels)
    (huv : u ≠ v) (ht : t ⊆ {a,u,v})
    (he : W.pos (a,e) < W.pos (c,false))
    (hremote : e = false → W.pos (c,false) < W.pos (a,true)) :
    (W.pull a c e pairing u v t).Ordered := by
  classical
  let V := W.pull a c e pairing u v t
  let idIn : ℕ → ℕ ⊕ Fin 2 := fun b => if b = u then .inr 0
    else if b = v then .inr 1 else .inl b
  have hidIn : Function.Injective idIn := by
    intro b d h
    by_cases hb : b = u <;> by_cases hd : d = u <;>
      by_cases hb' : b = v <;> by_cases hd' : d = v <;>
      simp_all [idIn,Fin.ext_iff]
  have hold (b : ℕ) (hb : b ∈ W.arrows ∨ b ∈ W.chordLabels) :
      b ≠ u ∧ b ≠ v := by
    exact ⟨fun h => hu (Finset.mem_union.mpr (h ▸ hb)),fun h => hv (Finset.mem_union.mpr (h ▸ hb))⟩
  have hactive (b : ℕ) (hb : b ∈ V.arrows ∨ b ∈ V.chordLabels)
      (hbu : b ≠ u) (hbv : b ≠ v) : b ∈ W.arrows ∨ b ∈ W.chordLabels := by
    rcases hb with hb | hb
    · exact Or.inl (by
        rcases Finset.mem_union.mp hb with hb | hb
        · exact Finset.mem_of_mem_erase hb
        · have hh : b = a := by simpa [hbu,hbv] using ht hb
          exact hh.symm ▸ ha)
    · exact Or.inr hb
  have hpos (b : ℕ) (f : Bool) : V.pos (b,f) =
      chordPullPosition W.pos a c e pairing (idIn b,f) := by
    by_cases hb : b = u <;> by_cases hb' : b = v <;> simp [V,pull,idIn,hb,hb',huv.symm]
  have hac : a ≠ c := fun h => ho.separate ha (h.symm ▸ hc)
  refine ⟨?_,?_,?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb,hbc⟩ := Finset.mem_inter.mp hb
    have ⟨hbu,hbv⟩ := hold b (Or.inr hbc)
    have hw := hactive b (Or.inl hb) hbu hbv
    rcases hw with hw | hw
    · exact ho.separate hw hbc
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact ho.separate (Finset.mem_of_mem_erase hb) hbc
      · have hh : b = a := by simpa [hbu,hbv] using ht hb
        exact ho.separate ha (hh ▸ hbc)
  · rintro ⟨b,f⟩ hb ⟨q,g⟩ hq h
    change b ∈ V.arrows ∨ b ∈ V.chordLabels at hb
    change q ∈ V.arrows ∨ q ∈ V.chordLabels at hq
    change V.pos (b,f) = V.pos (q,g) at h
    rw [hpos,hpos] at h
    have hh (k : ℕ) (z : Bool) (hk : k ∈ V.arrows ∨ k ∈ V.chordLabels) :
        ∀ j, (idIn k,z).1 = .inl j → j ∈ W.arrows ∨ j ∈ W.chordLabels := by
      intro j h
      by_cases hu' : k = u <;> by_cases hv' : k = v <;> simp [idIn,hu',hv',huv.symm] at h
      subst j
      exact hactive _ hk hu' hv'
    have hinj := chordPullPosition_injOn W.pos
      (S := {b | b ∈ W.arrows ∨ b ∈ W.chordLabels}) ho.2.1 hac
      (Or.inl ha) (Or.inr hc) e pairing
    have heq := hinj (hh b f hb) (hh q g hq) h
    have hf : f = g := congrArg Prod.snd heq
    exact Prod.ext (hidIn (congrArg Prod.fst heq)) hf
  · intro b hb
    change V.pos (b,false) < V.pos (b,true)
    rw [hpos,hpos]
    have hne := ho.arrow_chord_positions_ne (f := !e) (g := true) ha hc
    by_cases hbu : b = u
    · simpa [idIn,hbu] using chordPullPosition_fresh_ordered W.pos e pairing 0 hne
    by_cases hbv : b = v
    · simpa [idIn,hbv,huv.symm] using chordPullPosition_fresh_ordered W.pos e pairing 1 hne
    have hends := ho.2.2 b (hactive b hb hbu hbv)
    by_cases hba : b = a
    · subst b
      cases ee : e
      · have hr := hremote ee
        simp [idIn,hbu,hbv,chordPullPosition]
        omega
      · simp only [ee] at he
        simp [idIn,hbu,hbv,chordPullPosition]
        omega
    · simp [idIn,hbu,hbv,chordPullPosition_passive (e := e) (pairing := pairing) hba]
      omega

end GPVPositionedWord
end
end KnotRemanence
