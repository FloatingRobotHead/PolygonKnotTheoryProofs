module

public import KnotRemanence.GPVActivePackets
public import KnotRemanence.GPVTermination

@[expose] public section
namespace KnotRemanence
open Finset

variable {A : Type*} [DecidableEq A]

/-- Identify the arrow labels contributing a head or a tail to a cut.
Each arrow contributes at most once to a given counter. -/
def MixedGauss.prefixArrows [Fintype A] (D : MixedGauss A) (head : Bool)
    (cut : A × Bool) : Finset A := by
  classical
  exact D.arrows.filter (fun a =>
    ∃ dir sign, D.mark a = some (.arrow dir sign) ∧ D.before (a,dir == head) cut = true)

theorem ActiveGauss.prefixArrows_restrict [Fintype A] (D : ActiveGauss A) (s : Finset A)
    (head : Bool) (cut : A × Bool) (hc : D.val.mark cut.1 ≠ none)
    (hk : (D.val.restrict s).mark cut.1 = D.val.mark cut.1) :
    (D.restrict s).val.prefixArrows head cut = s ∩ D.val.prefixArrows head cut := by
  classical
  ext a
  rw [MixedGauss.prefixArrows,Finset.mem_filter,ActiveGauss.arrows_restrict,
    MixedGauss.prefixArrows,Finset.mem_inter,Finset.mem_inter,Finset.mem_filter]
  by_cases ha : a ∈ s
  · obtain ha' | ha' := em (a ∈ D.val.arrows)
    · obtain ⟨dir,σ,hm⟩ := MixedGauss.mem_arrows.mp ha'
      have hv : (D.val.restrict s).mark a = some (.arrow dir σ) := by
        simp [MixedGauss.restrict,hm,ha]
      have hp : (D.val.restrict s).mark cut.1 ≠ none := by rwa [hk]
      have hp' : ((D.val.restrict s).mark cut.1).isSome = true :=
        Option.isSome_iff_ne_none.mpr hp
      have hv' : (D.restrict s).val.mark a = some (.arrow dir σ) := hv
      have hb (b : Bool) : (D.restrict s).val.before (a,b) cut = D.val.before (a,b) cut := by
        change (((D.val.restrict s).mark a).isSome &&
          ((D.val.restrict s).mark cut.1).isSome && D.val.before (a,b) cut) = _
        rw [hv,hp']
        rfl
      simp [ha,ha',hv',hm,hb]
    · simp [ha']
  · simp [ha]

/-- With the next chord fixed, a retained subpacket strictly decreases
the lexicographic prefix count in either local pull geometry. If the old
pivot contributed a head, every packet head is beyond the cut. If the old
pivot contributed a tail, all packet endpoints are beyond the cut. The
passive arrows contribute the same counters on both sides. -/
theorem pullPacket_prefix_decreases {a : A}
    {H₀ T₀ H₁ T₁ passive packet t : Finset A}
    (ht : t ⊆ packet)
    (hH : H₁.erase a ∩ passive = H₀.erase a)
    (hT : T₁.erase a ∩ passive = T₀.erase a)
    (ha : a ∉ passive)
    (hcase : (a ∈ H₀ ∧ Disjoint H₁ packet) ∨
      (a ∉ H₀ ∧ a ∈ T₀ ∧ Disjoint H₁ packet ∧ Disjoint T₁ packet)) :
    Prod.Lex (· < ·) (· < ·)
      ((H₁ ∩ (passive ∪ t)).card,(T₁ ∩ (passive ∪ t)).card) (H₀.card,T₀.card) := by
  have hcount (S S₀ : Finset A) (he : S.erase a ∩ passive = S₀.erase a)
      (hd : Disjoint S packet) : S ∩ (passive ∪ t) = S₀.erase a := by
    rw [← he]
    ext b
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_erase]
    constructor
    · rintro ⟨hb,hp | hp⟩
      · exact ⟨⟨fun h => ha (h ▸ hp),hb⟩,hp⟩
      · exact (Finset.disjoint_left.mp hd hb (ht hp)).elim
    · rintro ⟨⟨_,hb⟩,hp⟩
      exact ⟨hb,Or.inl hp⟩
  rcases hcase with ⟨h,hd⟩ | ⟨h,h',hd,hd'⟩
  · rw [hcount H₁ H₀ hH hd]
    exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem h)
  · rw [hcount H₁ H₀ hH hd,Finset.erase_eq_of_notMem h,hcount T₁ T₀ hT hd']
    exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem h')

/-- Apply the prefix decrease to the normalized diagram of any chosen
subpacket, with the cut at either endpoint of a retained chord. -/
theorem ActiveGauss.pull_restrict_prefix_decreases [Fintype A] (D E : ActiveGauss A)
    {a : A} {cut : A × Bool} {sign : Bool} {packet t : Finset A}
    (ht : t ⊆ packet) (hc : E.val.mark cut.1 = some (.chord sign))
    (hH : (E.val.prefixArrows true cut).erase a ∩ D.val.arrows.erase a =
      (D.val.prefixArrows true cut).erase a)
    (hT : (E.val.prefixArrows false cut).erase a ∩ D.val.arrows.erase a =
      (D.val.prefixArrows false cut).erase a)
    (hcase : (a ∈ D.val.prefixArrows true cut ∧ Disjoint (E.val.prefixArrows true cut) packet) ∨
      (a ∉ D.val.prefixArrows true cut ∧ a ∈ D.val.prefixArrows false cut ∧
        Disjoint (E.val.prefixArrows true cut) packet ∧
        Disjoint (E.val.prefixArrows false cut) packet)) :
    let R := E.restrict (D.val.arrows.erase a ∪ t)
    Prod.Lex (· < ·) (· < ·)
      ((R.val.prefixArrows true cut).card,(R.val.prefixArrows false cut).card)
      ((D.val.prefixArrows true cut).card,(D.val.prefixArrows false cut).card) := by
  dsimp
  have hk : (E.val.restrict (D.val.arrows.erase a ∪ t)).mark cut.1 = E.val.mark cut.1 := by
    simp [MixedGauss.restrict,hc]
  have hn : E.val.mark cut.1 ≠ none := by simp [hc]
  rw [E.prefixArrows_restrict _ true cut hn hk,E.prefixArrows_restrict _ false cut hn hk,
    Finset.inter_comm _ (E.val.prefixArrows true cut),
    Finset.inter_comm _ (E.val.prefixArrows false cut)]
  exact pullPacket_prefix_decreases ht hH hT (Finset.notMem_erase _ _ ) hcase

end KnotRemanence
