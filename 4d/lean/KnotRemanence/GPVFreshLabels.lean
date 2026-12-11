module

public import KnotRemanence.GPVActivePackets
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {A B : Type*}

def newEndpoint (a : A × Bool) : (A ⊕ B) × Bool := (.inl a.1,a.2)

/-- A finite change of label set introduces inactive slots without changing
the original diagram, including its endpoint order on all retained labels. -/
def MixedGauss.withFresh (D : MixedGauss A) (B : Type*) : MixedGauss (A ⊕ B) where
  mark := Sum.elim D.mark (fun _ => none)
  before i j := match i.1,j.1 with
    | .inl a,.inl b => D.before (a,i.2) (b,j.2)
    | _,_ => false

theorem MixedGauss.withFresh_mask (D : MixedGauss A) :
    (D.withFresh B).mask = D.mask.withFresh B := by
  ext : 1
  · rfl
  · funext ⟨a,e⟩ ⟨b,f⟩
    cases a <;> cases b <;> simp [MixedGauss.withFresh,MixedGauss.mask]

def ActiveGauss.withFresh (D : ActiveGauss A) (B : Type*) : ActiveGauss (A ⊕ B) :=
  ⟨D.val.withFresh B,by rw [MixedGauss.withFresh_mask,D.property]⟩

theorem ActiveGauss.withFresh_injective : Function.Injective (fun D : ActiveGauss A => D.withFresh B) := by
  intro D E h
  apply Subtype.ext
  apply MixedGauss.ext
  · funext a
    exact congrArg (fun x : ActiveGauss (A ⊕ B) => x.val.mark (.inl a)) h
  · funext a b
    exact congrArg (fun x : ActiveGauss (A ⊕ B) =>
      x.val.before (newEndpoint a) (newEndpoint b)) h

variable [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

theorem MixedGauss.withFresh_arrows (D : MixedGauss A) :
    (D.withFresh B).arrows = D.arrows.map Function.Embedding.inl := by
  ext a
  cases a <;> simp [MixedGauss.mem_arrows,MixedGauss.withFresh]

theorem MixedGauss.withFresh_chords (D : MixedGauss A) :
    (D.withFresh B).chords = D.chords.map Function.Embedding.inl := by
  ext a
  cases a <;> simp [MixedGauss.mem_chords,MixedGauss.withFresh]

/-- Adding inactive labels commutes with every arrow restriction. -/
theorem MixedGauss.withFresh_restrict (D : MixedGauss A) (s : Finset A) :
    (D.withFresh B).restrict (s.map Function.Embedding.inl) = (D.restrict s).withFresh B := by
  ext : 1
  · funext a
    cases a with
    | inl a => simp [MixedGauss.withFresh,MixedGauss.restrict]
    | inr b => simp [MixedGauss.withFresh,MixedGauss.restrict]
  · rfl

theorem ActiveGauss.withFresh_restrict (D : ActiveGauss A) (s : Finset A) :
    (D.withFresh B).restrict (s.map Function.Embedding.inl) = (D.restrict s).withFresh B := by
  apply Subtype.ext
  change ((D.val.withFresh B).restrict (s.map Function.Embedding.inl)).mask =
    (D.val.restrict s).mask.withFresh B
  rw [MixedGauss.withFresh_restrict,MixedGauss.withFresh_mask]

/-- Two genuinely fresh labels are available on an arbitrary finite
diagram. The original pivot and both new crossings form a three-element
packet, regardless of how many times slots have previously been added. -/
theorem ActiveGauss.withTwoFresh_packet (D : ActiveGauss A) {a : A} (ha : a ∈ D.val.arrows) :
    let E := D.withFresh (Fin 2)
    let b : A ⊕ Fin 2 := .inl a
    let u : A ⊕ Fin 2 := .inr 0
    let v : A ⊕ Fin 2 := .inr 1
    b ∈ E.val.arrows ∧ E.val.mark u = none ∧ E.val.mark v = none ∧
      (pullPacket b u v).card = 3 := by
  dsimp only
  refine ⟨?_,rfl,rfl,pullPacket_card (by simp) (by simp) (by simp)⟩
  change Sum.inl a ∈ (D.val.withFresh (Fin 2)).arrows
  rw [MixedGauss.withFresh_arrows]
  exact Finset.mem_map_of_mem _ ha

end
end KnotRemanence
