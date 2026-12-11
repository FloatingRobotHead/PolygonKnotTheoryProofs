module

public import KnotRemanence.GPVFreshLabels

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {A : Type*} [DecidableEq A]

/-- Put the pivot after the first chord end and bracket the original
second branch and second chord end with two new crossings. The pairing
bit reflects the traversal orientation on the second branch. -/
def chordPullPosition (pos : A × Bool → ℕ) (a c : A) (e pairing : Bool)
    (i : (A ⊕ Fin 2) × Bool) : ℕ :=
  match i.1 with
  | .inl b =>
    if (b,i.2) = (a,e) then 4*pos (c,false)+3 else 4*pos (b,i.2)+2
  | .inr k =>
    let useOther := i.2 != decide (pos (a,!e) < pos (c,true))
    let early := (k.val = 0)
    if useOther then 4*pos (a,!e)+(if early then 1 else 3)
    else 4*pos (c,true)+(if early = (pairing = true) then 1 else 3)

theorem chordPullPosition_passive {pos : A × Bool → ℕ} {a c b : A} {e pairing f : Bool}
    (hb : b ≠ a) :
    chordPullPosition pos a c e pairing (.inl b,f) = 4*pos (b,f)+2 := by
  simp [chordPullPosition,hb]

theorem chordPullPosition_moves_pivot (pos : A × Bool → ℕ) (a c : A) (e pairing : Bool) :
    chordPullPosition pos a c e pairing (.inl a,e) = 4*pos (c,false)+3 := by
  simp [chordPullPosition]

theorem chordPullPosition_pivot_after_chord (pos : A × Bool → ℕ)
    {a c : A} (hac : a ≠ c) (e pairing : Bool) :
    chordPullPosition pos a c e pairing (.inl c,false) <
      chordPullPosition pos a c e pairing (.inl a,e) := by
  rw [chordPullPosition_passive hac.symm,chordPullPosition_moves_pivot]
  omega

/-- Pulling a head leaves all packet heads beyond the chord cut in
the chart where the remote over-strand precedes the singular branches. -/
theorem chordPullPosition_fresh_heads_after (pos : A × Bool → ℕ) {a c : A}
    (hac : a ≠ c) (hother : pos (a,false) < pos (c,true))
    (hchord : pos (c,false) < pos (c,true)) (pairing : Bool) (k : Fin 2) :
    chordPullPosition pos a c true pairing (.inl c,false) <
      chordPullPosition pos a c true pairing (.inr k,true) := by
  rw [chordPullPosition_passive hac.symm]
  simp [chordPullPosition,hother]
  split <;> omega

/-- Pulling a tail at the preceding endpoint places both new crossings
entirely after the chord cut whenever the remote branch begins there. -/
theorem chordPullPosition_fresh_ends_after (pos : A × Bool → ℕ) {a c : A}
    (hac : a ≠ c) (hother : pos (c,false) < pos (a,true))
    (hchord : pos (c,false) < pos (c,true)) (pairing : Bool) (k : Fin 2) (f : Bool) :
    chordPullPosition pos a c false pairing (.inl c,false) <
      chordPullPosition pos a c false pairing (.inr k,f) := by
  rw [chordPullPosition_passive hac.symm]
  simp only [chordPullPosition,Bool.not_false]
  split <;> split <;> omega

/-- The endpoint placement gives an actual local split for any finite
input word. The ordering data of passive arrows are proved to agree by
arithmetic, and two unused labels are constructed for each input. -/
theorem ActiveGauss.placedPacket_localSplit [Fintype A] (D : ActiveGauss A)
    (pos : A × Bool → ℕ)
    (horder : ∀ i j, D.val.mark i.1 ≠ none → D.val.mark j.1 ≠ none →
      D.val.before i j = decide (pos i < pos j))
    {a : A} (ha : a ∈ D.val.arrows) (c : A) (e pairing du su dv sv : Bool) :
    let E := D.withFresh (Fin 2)
    let b : A ⊕ Fin 2 := .inl a
    let u : A ⊕ Fin 2 := .inr 0
    let v : A ⊕ Fin 2 := .inr 1
    let p := chordPullPosition pos a c e pairing
    let F := (E.val.insertPullPair u v du su dv sv (fun i j => decide (p i < p j))).active
    ActiveGauss.subdiagrams.LocalSplit (fun _ => FreeAbelianGroup.of F)
      (F.packetStep b (pullPacket b u v)) E := by
  let E := D.withFresh (Fin 2)
  let b : A ⊕ Fin 2 := .inl a
  let u : A ⊕ Fin 2 := .inr 0
  let v : A ⊕ Fin 2 := .inr 1
  let p := chordPullPosition pos a c e pairing
  have h := D.withTwoFresh_packet ha
  change ActiveGauss.subdiagrams.LocalSplit _
    (((E.val.insertPullPair u v du su dv sv (fun i j => decide (p i < p j))).active).packetStep
      b (pullPacket b u v)) E
  apply E.pullPair_localSplit h.1 h.2.1 h.2.2.1 du su dv sv _
  intro t ht i j hi hj
  have present (i : (A ⊕ Fin 2) × Bool) (hm : (E.val.restrict t).mark i.1 ≠ none) :
      ∃ z : A, i.1 = .inl z ∧ z ≠ a ∧ D.val.mark z ≠ none := by
    cases hlabel : i.1 with
    | inr k =>
      have hn : E.val.mark i.1 = none := by
        rw [hlabel]
        rfl
      exact (hm (E.val.restrict_mark_none_of_none t hn)).elim
    | inl z =>
      have hn : D.val.mark z ≠ none := by
        intro hz
        exact hm (E.val.restrict_mark_none_of_none t (by rw [hlabel]; exact hz))
      have hz : z ≠ a := by
        intro he
        subst z
        have hmem : (Sum.inl a : A ⊕ Fin 2) ∉ t :=
          fun h' => Finset.notMem_erase _ _ (ht h')
        obtain ⟨dir,sgn,hm₀⟩ := MixedGauss.mem_arrows.mp ha
        have hm₁ : E.val.mark (.inl a) = some (.arrow dir sgn) := hm₀
        apply hm
        rw [hlabel]
        simp [MixedGauss.restrict,hm₁,hmem]
      exact ⟨z,rfl,hz,hn⟩
  obtain ⟨z,hiz,hza,hz⟩ := present i hi
  obtain ⟨w,hjw,hwa,hw⟩ := present j hj
  have hi' : i = (Sum.inl z,i.2) := Prod.ext hiz rfl
  have hj' : j = (Sum.inl w,j.2) := Prod.ext hjw rfl
  calc
    decide (p i < p j) =
        decide (chordPullPosition pos a c e pairing (.inl z,i.2) <
          chordPullPosition pos a c e pairing (.inl w,j.2)) := by
      rw [decide_eq_decide]
      exact (congrArg₂ (fun i j => p i < p j) hi' hj').to_iff
    _ = decide (pos (z,i.2) < pos (w,j.2)) := by
      rw [chordPullPosition_passive hza,chordPullPosition_passive hwa,decide_eq_decide]
      omega
    _ = D.val.before (z,i.2) (w,j.2) := (horder _ _ hz hw).symm
    _ = E.val.before i j := by
      unfold E ActiveGauss.withFresh
      show _ = (D.val.withFresh (Fin 2)).before i j
      simp [MixedGauss.withFresh,hiz,hjw]

end
end KnotRemanence
