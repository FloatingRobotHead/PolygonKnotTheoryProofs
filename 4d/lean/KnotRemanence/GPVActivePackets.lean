module

public import KnotRemanence.ActiveGauss

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

def pullPacket (a u v : A) : Finset A := {a,u,v}

theorem pullPacket_card {a u v : A} (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v) :
    (pullPacket a u v).card = 3 := by
  simp [pullPacket,card_insert_of_notMem,Finset.mem_insert,hau,hav,huv]

theorem MixedGauss.notMem_arrows_of_none (D : MixedGauss A) {a : A}
    (h : D.mark a = none) : a ∉ D.arrows := by
  simp [MixedGauss.mem_arrows,h]

theorem ActiveGauss.pullPair_arrows (D : ActiveGauss A) {a u v : A}
    (ha : a ∈ D.val.arrows) (du su dv sv : Bool) (order : (A × Bool) → (A × Bool) → Bool) :
    (D.val.insertPullPair u v du su dv sv order).active.val.arrows =
      (D.val.arrows.erase a) ∪ pullPacket a u v := by
  rw [show (D.val.insertPullPair u v du su dv sv order).active.val.arrows =
      (D.val.insertPullPair u v du su dv sv order).arrows from rfl,
    MixedGauss.insertPullPair_arrows]
  ext i
  simp only [pullPacket,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase,Finset.mem_union]
  by_cases h : i = a
  · subst i
    simp [ha]
  · tauto

def ActiveGauss.packetStep (pulled : ActiveGauss A) (pivot : A) (packet : Finset A)
    (x : ActiveGauss A) : FreeAbelianGroup (ActiveGauss A) :=
  ∑ t ∈ packet.powerset.erase ∅,
    FreeAbelianGroup.of (pulled.restrict ((x.val.arrows.erase pivot) ∪ t))

/-- The full packet in the ordinary reduction and its nonempty restrictions
in the arrow reduction give the local GPV splitting equation on the
normalized diagram space. The order-change premise concerns only pairs of
endpoints surviving the passive restriction. -/
theorem ActiveGauss.pullPair_localSplit (D : ActiveGauss A) {a u v : A}
    (ha : a ∈ D.val.arrows) (hu : D.val.mark u = none) (hv : D.val.mark v = none)
    (du su dv sv : Bool) (order : (A × Bool) → (A × Bool) → Bool)
    (ho : ∀ t ⊆ D.val.arrows.erase a, ∀ i j,
      (D.val.restrict t).mark i.1 ≠ none → (D.val.restrict t).mark j.1 ≠ none →
      order i j = D.val.before i j) :
    let pulled := (D.val.insertPullPair u v du su dv sv order).active
    let packet := pullPacket a u v
    ActiveGauss.subdiagrams.LocalSplit (fun _ => FreeAbelianGroup.of pulled)
      (pulled.packetStep a packet) D := by
  let E := (D.val.insertPullPair u v du su dv sv order).active
  let packet := pullPacket a u v
  have hna : u ∉ D.val.arrows := D.val.notMem_arrows_of_none hu
  have hnb : v ∉ D.val.arrows := D.val.notMem_arrows_of_none hv
  have hd : Disjoint (D.val.arrows.erase a) packet := by
    rw [Finset.disjoint_left]
    intro i hi h
    rcases (show i = a ∨ i = u ∨ i = v from by simpa [packet,pullPacket] using h) with
      rfl | rfl | rfl
    · exact Finset.notMem_erase _ _ hi
    · exact hna (Finset.mem_of_mem_erase hi)
    · exact hnb (Finset.mem_of_mem_erase hi)
  change ActiveGauss.subdiagrams.LocalSplit (fun _ => FreeAbelianGroup.of E)
    (E.packetStep a packet) D
  apply SubdiagramSystem.localSplit_chord_move ActiveGauss.subdiagrams _ _ D E a ha packet
    hd rfl (D.pullPair_arrows ha du su dv sv order)
  · intro t ht
    change (((D.val.insertPullPair u v du su dv sv order).active.val.restrict t).active) =
        (D.val.restrict t).active
    apply Subtype.ext
    change ((D.val.insertPullPair u v du su dv sv order).mask.restrict t).mask =
        (D.val.restrict t).mask
    rw [MixedGauss.restrict_mask]
    have he := D.val.insertPullPair_passive u v t hu hv
      (fun h => hna (Finset.mem_of_mem_erase (ht h)))
      (fun h => hnb (Finset.mem_of_mem_erase (ht h))) du su dv sv order (ho t ht)
    exact congrArg Subtype.val he
  · intro t ht
    have ha' : a ∉ t := fun h => Finset.notMem_erase _ _ (ht h)
    have hs : insert a t ⊆ D.val.arrows :=
      Finset.insert_subset_iff.mpr ⟨ha,fun i hi => Finset.mem_of_mem_erase (ht hi)⟩
    change (∑ u ∈ packet.powerset.erase ∅, FreeAbelianGroup.of
      (E.restrict (((D.restrict (insert a t)).val.arrows.erase a) ∪ u))) = _
    rw [ActiveGauss.arrows_restrict,Finset.inter_eq_left.mpr hs,Finset.erase_insert ha']
    rfl

end
end KnotRemanence
