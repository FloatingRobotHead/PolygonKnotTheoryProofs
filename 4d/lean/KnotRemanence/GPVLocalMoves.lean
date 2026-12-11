module

public import KnotRemanence.GPVReduction
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

@[expose] public section
namespace KnotRemanence

open Finset
noncomputable section

variable {A D G : Type*} [DecidableEq A] [AddCommGroup G]

theorem powerset_sum_containing (f : Finset A → G) {a : A} {s : Finset A} (ha : a ∉ s) :
    (∑ t ∈ ((insert a s).powerset.filter fun t => a ∈ t), f t) =
      ∑ t ∈ s.powerset, f (insert a t) := by
  rw [Finset.sum_filter,Finset.sum_powerset_insert ha]
  have h₀ : ∑ t ∈ s.powerset, (if a ∈ t then f t else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact if_neg (fun h => ha (Finset.mem_powerset.mp ht h))
  simp [h₀]

theorem powerset_sum_avoiding (f : Finset A → G) {a : A} {s : Finset A} (ha : a ∉ s) :
    (∑ t ∈ ((insert a s).powerset.filter fun t => a ∉ t), f t) =
      ∑ t ∈ s.powerset, f t := by
  rw [Finset.sum_filter,Finset.sum_powerset_insert ha]
  have h₀ : ∑ t ∈ s.powerset, (if a ∉ t then f t else 0) = ∑ t ∈ s.powerset, f t := by
    apply Finset.sum_congr rfl
    intro t ht
    exact if_pos (fun h => ha (Finset.mem_powerset.mp ht h))
  simpa using h₀

/-- The passive and local choices separate when the label sets are disjoint. -/
theorem powerset_sum_disjoint_union (f : Finset A → G) {s t : Finset A}
    (h : Disjoint s t) :
    (∑ u ∈ (s ∪ t).powerset, f u) =
      ∑ v ∈ s.powerset, ∑ w ∈ t.powerset, f (v ∪ w) := by
  induction t using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a t ha ih =>
    have hs : a ∉ s := fun hh => Finset.disjoint_left.mp h hh (Finset.mem_insert_self _ _)
    have hst : Disjoint s t := h.mono_right (Finset.subset_insert _ _)
    have hna : a ∉ s ∪ t := by simp [hs,ha]
    rw [Finset.union_insert,Finset.sum_powerset_insert hna,ih _ hst,ih _ hst]
    simp_rw [Finset.sum_powerset_insert ha]
    rw [Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.union_insert]

theorem powerset_sum_nonempty_add_empty (f : Finset A → G) (s : Finset A) :
    (∑ t ∈ s.powerset, f t) =
      (∑ t ∈ s.powerset.erase ∅, f t) + f ∅ :=
  (Finset.sum_erase_add s.powerset f (by simp)).symm

/-- A move acts only on subdiagrams containing its pivot. The other face is
an unchanged sum of restrictions. This gives the §4.H identity directly. -/
theorem SubdiagramSystem.localSplit_of_pivot (B : SubdiagramSystem A D)
    (P Q : D → FreeAbelianGroup D) (x : D) (a : A) (ha : a ∈ B.arrows x)
    (he : FreeAbelianGroup.lift B.zeta (P x) =
      ∑ t ∈ ((B.arrows x).erase a).powerset,
        (Q (B.restrict x (insert a t)) + FreeAbelianGroup.of (B.restrict x t))) :
    B.LocalSplit P Q x := by
  let u := (B.arrows x).powerset.filter (fun s => a ∈ s)
  have hu : u ⊆ (B.arrows x).powerset := Finset.filter_subset _ _
  have hin : B.arrows x ∈ u := by simp [u,ha]
  refine ⟨u,hu,hin,?_⟩
  have hfull : insert a ((B.arrows x).erase a) = B.arrows x := Finset.insert_erase ha
  have hleft (f : Finset A → FreeAbelianGroup D) :
      (∑ s ∈ u, f s) = ∑ t ∈ ((B.arrows x).erase a).powerset, f (insert a t) := by
    unfold u
    have hh := powerset_sum_containing f (Finset.notMem_erase a (B.arrows x))
    rwa [hfull] at hh
  have hright (f : Finset A → FreeAbelianGroup D) :
      (∑ s ∈ (B.arrows x).powerset \ u, f s) = ∑ t ∈ ((B.arrows x).erase a).powerset, f t := by
    have hs : (B.arrows x).powerset \ u =
        (B.arrows x).powerset.filter (fun s => a ∉ s) := by
      ext t
      simp only [u,Finset.mem_sdiff,Finset.mem_filter]
      tauto
    rw [hs]
    have hh := powerset_sum_avoiding f (Finset.notMem_erase a (B.arrows x))
    rwa [hfull] at hh
  simp only [map_sum,FreeAbelianGroup.lift_apply_of]
  rw [hleft,hright,he,Finset.sum_add_distrib]

/-- Bad-arrow replacement consists of the sign-and-direction flip and a
signed singular term. The scalar can be zero when the singular term is
discarded at the chord cutoff. The hypotheses describe the finite context
of the replacement on both faces of the pivot. -/
theorem SubdiagramSystem.localSplit_arrow_move (B : SubdiagramSystem A D)
    (P Q : D → FreeAbelianGroup D) (x flipped singular : D)
    (a : A) (ha : a ∈ B.arrows x) (ε : ℤ)
    (hp : P x = FreeAbelianGroup.of flipped + ε • FreeAbelianGroup.of singular)
    (hflip : B.arrows flipped = B.arrows x)
    (hsing : B.arrows singular = (B.arrows x).erase a)
    (hpassive : ∀ t ⊆ (B.arrows x).erase a, B.restrict flipped t = B.restrict x t)
    (hq : ∀ t ⊆ (B.arrows x).erase a,
      Q (B.restrict x (insert a t)) =
        FreeAbelianGroup.of (B.restrict flipped (insert a t)) +
          ε • FreeAbelianGroup.of (B.restrict singular t)) : B.LocalSplit P Q x := by
  apply B.localSplit_of_pivot P Q x a ha
  rw [hp,map_add,map_zsmul]
  simp only [FreeAbelianGroup.lift_apply_of,SubdiagramSystem.zeta,hflip,hsing,Finset.sum_add_distrib]
  set s := (B.arrows x).erase a with hs
  have hfull : insert a s = B.arrows x := Finset.insert_erase ha
  have hpart := Finset.sum_powerset_insert (Finset.notMem_erase a (B.arrows x))
    (fun t => FreeAbelianGroup.of (B.restrict flipped t))
  rw [hfull] at hpart
  rw [hpart]
  have h₁ : (∑ t ∈ s.powerset, FreeAbelianGroup.of (B.restrict flipped t)) =
      ∑ t ∈ s.powerset, FreeAbelianGroup.of (B.restrict x t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [hpassive t (Finset.mem_powerset.mp ht)]
  have h₂ : (∑ t ∈ s.powerset, Q (B.restrict x (insert a t))) =
      (∑ t ∈ s.powerset, FreeAbelianGroup.of (B.restrict flipped (insert a t))) +
      ε • (∑ t ∈ s.powerset, FreeAbelianGroup.of (B.restrict singular t)) := by
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    exact fun t ht => hq t (Finset.mem_powerset.mp ht)
  rw [h₁,h₂]
  abel

/-- Bad-chord replacement introduces a fresh packet of local arrows. The
ordinary reduction includes its full packet and the arrow reduction sums
over its nonempty packets. With three new arrows the latter has seven terms. -/
theorem SubdiagramSystem.localSplit_chord_move (B : SubdiagramSystem A D)
    (P Q : D → FreeAbelianGroup D) (x pulled : D)
    (a : A) (ha : a ∈ B.arrows x) (packet : Finset A)
    (hdisj : Disjoint ((B.arrows x).erase a) packet)
    (hp : P x = FreeAbelianGroup.of pulled)
    (hfull : B.arrows pulled = ((B.arrows x).erase a) ∪ packet)
    (hpassive : ∀ t ⊆ (B.arrows x).erase a, B.restrict pulled t = B.restrict x t)
    (hq : ∀ t ⊆ (B.arrows x).erase a,
      Q (B.restrict x (insert a t)) =
        ∑ u ∈ packet.powerset.erase ∅, FreeAbelianGroup.of (B.restrict pulled (t ∪ u))) :
    B.LocalSplit P Q x := by
  apply B.localSplit_of_pivot P Q x a ha
  rw [hp,FreeAbelianGroup.lift_apply_of,SubdiagramSystem.zeta,hfull,
    powerset_sum_disjoint_union _ hdisj]
  apply Finset.sum_congr rfl
  intro t ht
  have hsub := Finset.mem_powerset.mp ht
  rw [powerset_sum_nonempty_add_empty,hq t hsub,Finset.union_empty,hpassive t hsub]

theorem three_arrow_packet_terms (packet : Finset A) (h : packet.card = 3) :
    (packet.powerset.erase ∅).card = 7 := by
  rw [Finset.card_erase_of_mem (by simp),Finset.card_powerset,h]
  rfl

/-- A nonempty packet term cannot have lower total degree than the input:
it replaces one ordinary pivot and retains every singular chord. -/
theorem SubdiagramSystem.chord_packet_degree (B : SubdiagramSystem A D)
    (x pulled : D) (a : A) (ha : a ∈ B.arrows x) (packet t : Finset A)
    (hdisj : Disjoint ((B.arrows x).erase a) packet)
    (hfull : B.arrows pulled = ((B.arrows x).erase a) ∪ packet)
    (hc : B.chords pulled = B.chords x)
    (ht : t ∈ packet.powerset.erase ∅) :
    B.degree x ≤ B.degree (B.restrict pulled (((B.arrows x).erase a) ∪ t)) := by
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)
  have ht0 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht))
  have hsub' : ((B.arrows x).erase a) ∪ t ⊆ B.arrows pulled := by
    rw [hfull]
    exact Finset.union_subset_union (fun _ h => h) hsub
  unfold SubdiagramSystem.degree
  rw [B.arrows_restrict _ _ hsub',B.chords_restrict _ _ hsub',hc,
    Finset.card_union_of_disjoint (hdisj.mono_right hsub),Finset.card_erase_of_mem ha]
  have ha0 := Finset.card_pos.mpr ⟨a,ha⟩
  omega

end
end KnotRemanence
