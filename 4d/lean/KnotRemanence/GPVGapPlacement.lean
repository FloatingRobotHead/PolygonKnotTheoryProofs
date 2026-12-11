module

public import KnotRemanence.GPVGapReduction
public import KnotRemanence.GPVPlacedPacket

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

/-- The positioned data used during the reduction. Arrow signs and chord
signs do not enter the termination counters. -/
structure GPVPositionedWord where
  chordLabels : Finset ℕ
  arrows : Finset ℕ
  pos : ℕ × Bool → ℕ
  forward : ℕ → Bool

namespace GPVPositionedWord

def chordPositions (W : GPVPositionedWord) : Finset ℕ :=
  (W.chordLabels ×ˢ (Finset.univ : Finset Bool)).image W.pos

def gapAt (W : GPVPositionedWord) (n : ℕ) : ℕ :=
  (W.chordPositions.filter (· < n)).card

def gaps (W : GPVPositionedWord) : GPVGapWord where
  chords := W.chordLabels.card
  cuts := W.chordLabels.image (fun c => W.gapAt (W.pos (c,false)))
  arrows := W.arrows
  gap a e := W.gapAt (W.pos (a,e))
  forward := W.forward

/-- A chord position separates distinct gaps. -/
theorem gapAt_lt_of_chord_between (W : GPVPositionedWord) {n k m : ℕ}
    (hk : k ∈ W.chordPositions) (hl : n ≤ k) (hr : k < m) :
    W.gapAt n < W.gapAt m := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => by
    obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,by omega⟩,?_⟩
  intro he
  have hin : k ∈ W.chordPositions.filter (· < m) := Finset.mem_filter.mpr ⟨hk,hr⟩
  have hi : k ∈ W.chordPositions.filter (· < n) := he ▸ hin
  exact (not_lt_of_ge hl) (Finset.mem_filter.mp hi).2

theorem gapAt_mono (W : GPVPositionedWord) : Monotone W.gapAt :=
  fun _ _ h => Finset.card_le_card (fun _ hk =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.trans_le h⟩)

theorem chordPosition_mem (W : GPVPositionedWord) {c : ℕ} (hc : c ∈ W.chordLabels) (e : Bool) :
    W.pos (c,e) ∈ W.chordPositions :=
  mem_image_of_mem _ (mem_product.mpr ⟨hc,mem_univ _⟩)

theorem gapAt_eq_of_no_chord_between (W : GPVPositionedWord) {n m : ℕ}
    (h : n ≤ m) (hno : ∀ k ∈ W.chordPositions, ¬ (n ≤ k ∧ k < m)) :
    W.gapAt n = W.gapAt m := by
  unfold gapAt
  congr 1
  ext k
  simp only [mem_filter]
  constructor
  · exact fun ⟨hk,hlt⟩ => ⟨hk,hlt.trans_le h⟩
  · exact fun ⟨hk,hlt⟩ => ⟨hk, by have hn := hno k hk; omega⟩

/-- A positioned word has distinct active endpoints and every label's
first endpoint precedes its second. -/
def Ordered (W : GPVPositionedWord) : Prop :=
  (W.arrows ∩ W.chordLabels = ∅) ∧
  Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} ∧
  ∀ i, i ∈ W.arrows ∨ i ∈ W.chordLabels → W.pos (i,false) < W.pos (i,true)

/-- The two alternatives in selecting the first obstruction of a
positioned word. The chord witness is its preceding arrow endpoint. -/
def BadPosition (W : GPVPositionedWord) (n : ℕ) : Prop :=
  (∃ b ∈ W.arrows, W.forward b = false ∧ W.pos (b,false) = n) ∨
  ∃ k ∈ W.chordLabels, W.pos (k,false) = n ∧
    ∃ b ∈ W.arrows, ∃ f : Bool, W.pos (b,f) < n ∧
      ∀ q ∈ W.chordPositions, ¬ (W.pos (b,f) < q ∧ q < n)

theorem exists_badPosition_of_pending (W : GPVPositionedWord) (ho : W.Ordered)
    {k : ℕ} (hk : k ∈ W.gaps.pending) :
    ∃ c ∈ W.chordLabels, W.gapAt (W.pos (c,false)) = k ∧
      ∃ n, W.BadPosition n ∧ n ≤ W.pos (c,false) := by
  obtain ⟨hcut,h⟩ := (W.gaps.mem_pending _).mp hk
  obtain ⟨c,hc,hkc⟩ := Finset.mem_image.mp hcut
  change W.gapAt (W.pos (c,false)) = k at hkc
  have cut_le (b : ℕ) (f : Bool) (hle : W.gapAt (W.pos (b,f)) ≤ k) :
      W.pos (b,f) ≤ W.pos (c,false) := by
    by_contra! hgt
    exact (not_lt_of_ge (hkc ▸ hle))
      (W.gapAt_lt_of_chord_between (W.chordPosition_mem hc false) le_rfl hgt)
  refine ⟨c,hc,hkc,?_⟩
  rcases h with ⟨b,hb,hbcut⟩ | ⟨j,hj,hjk,b,hb,f,hgap⟩
  · obtain ⟨hb,hfor⟩ := Finset.mem_filter.mp hb
    exact ⟨W.pos (b,false),Or.inl ⟨b,hb,hfor,rfl⟩,cut_le b false hbcut⟩
  · obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hj
    change W.gapAt (W.pos (q,false)) = j at heq
    change W.gapAt (W.pos (b,f)) = j at hgap
    change b ∈ W.arrows at hb
    have hne : W.pos (b,f) ≠ W.pos (q,false) := by
      intro he
      have hr : b = q := congrArg Prod.fst ((show Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} from ho.2.1)
        (x₁ := (b,f)) (x₂ := (q,false)) (Or.inl hb) (Or.inr hq) he)
      subst q
      have hh : b ∈ W.arrows ∩ W.chordLabels := mem_inter.mpr ⟨hb,hq⟩
      simp [ho.1] at hh
    have hlt : W.pos (b,f) < W.pos (q,false) := by
      by_contra! hge
      have hstrict := lt_of_le_of_ne hge (Ne.symm hne)
      have ht := W.gapAt_lt_of_chord_between (W.chordPosition_mem hq false) le_rfl hstrict
      rw [heq,hgap] at ht
      exact (lt_irrefl _ ht).elim
    refine ⟨W.pos (q,false),Or.inr ⟨q,hq,rfl,b,hb,f,hlt,?_⟩,cut_le q false (heq ▸ hjk)⟩
    intro x hx hh
    have ht := W.gapAt_lt_of_chord_between hx hh.1.le hh.2
    rw [heq,hgap] at ht
    exact lt_irrefl _ ht

theorem first_arrow_reverses (W : GPVPositionedWord) (ho : W.Ordered)
    {d a : ℕ} (ha : a ∈ W.arrows) (hf : W.forward a = false)
    (hfirst : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n) :
    GPVGapWord.Earlier d (W.gaps.flip a) W.gaps := by
  apply GPVGapWord.earlier_flip (Finset.mem_filter.mpr ⟨ha,hf⟩)
  intro k hk
  obtain ⟨c,_,hck,n,hn,hnc⟩ := W.exists_badPosition_of_pending ho hk
  exact hck ▸ W.gapAt_mono ((hfirst n hn).trans hnc)

/-- Order hypotheses for the actual pivot selection, converted to the
gap hypotheses required by the common reduction rank. -/
theorem first_pull_at_predecessor (W : GPVPositionedWord) (ho : W.Ordered)
    {a c : ℕ} {e : Bool} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (he : W.pos (a,e) < W.pos (c,false))
    (hbetween : ∀ b, b ∈ W.arrows ∨ b ∈ W.chordLabels → ∀ f : Bool,
      ¬ (W.pos (a,e) < W.pos (b,f) ∧ W.pos (b,f) < W.pos (c,false)))
    (hfirst : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n) :
    GPVGapWord.FirstPull W.gaps a e (W.gapAt (W.pos (c,false))) := by
  have hne {f g : Bool} : W.pos (a,f) ≠ W.pos (c,g) := by
    intro h
    have hh : a = c := congrArg Prod.fst ((show Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} from ho.2.1)
        (x₁ := (a,f)) (x₂ := (c,g)) (Or.inl ha) (Or.inr hc) h)
    subst c
    have hm : a ∈ W.arrows ∩ W.chordLabels := mem_inter.mpr ⟨ha,hc⟩
    simp [ho.1] at hm
  refine ⟨ha,?_,?_,mem_image_of_mem _ hc,?_,?_⟩
  · by_contra! hf
    have hh : W.forward a = false := Bool.eq_false_iff.mpr hf
    have hlt := hfirst (W.pos (a,false)) (Or.inl ⟨a,ha,hh,rfl⟩)
    have hends := ho.2.2 a (Or.inl ha)
    cases e <;> simp_all <;> omega
  · apply W.gapAt_eq_of_no_chord_between he.le
    intro k hk hh
    obtain ⟨⟨b,f⟩,hb,rfl⟩ := Finset.mem_image.mp hk
    have hb' := (Finset.mem_product.mp hb).1
    have hne' : W.pos (a,e) ≠ W.pos (b,f) := by
      intro h
      have h' : a = b := congrArg Prod.fst ((show Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} from ho.2.1)
        (x₁ := (a,e)) (x₂ := (b,f)) (Or.inl ha) (Or.inr hb') h)
      subst b
      have hm : a ∈ W.arrows ∩ W.chordLabels := mem_inter.mpr ⟨ha,hb'⟩
      simp [ho.1] at hm
    exact hbetween b (Or.inr hb') f ⟨lt_of_le_of_ne hh.1 hne',hh.2⟩
  · intro k hk
    obtain ⟨b,_,hb,n,hn,hnc⟩ := W.exists_badPosition_of_pending ho hk
    exact hb ▸ W.gapAt_mono ((hfirst n hn).trans hnc)
  · intro hf
    subst e
    apply W.gapAt_lt_of_chord_between (W.chordPosition_mem hc false) le_rfl
    have hends := ho.2.2 a (Or.inl ha)
    have hn := hbetween a (Or.inl ha) true
    have hne' : W.pos (a,true) ≠ W.pos (c,false) := hne
    omega

/-- Positions of the packet with two chosen fresh natural labels. The
ordering within the second transverse strand is given by the pairing bit. -/
def pull (W : GPVPositionedWord) (a c : ℕ) (e pairing : Bool) (u v : ℕ)
    (packet : Finset ℕ) : GPVPositionedWord where
  chordLabels := W.chordLabels
  arrows := W.arrows.erase a ∪ packet
  pos i := chordPullPosition W.pos a c e pairing
    (if i.1 = u then (.inr 0,i.2) else if i.1 = v then (.inr 1,i.2) else (.inl i.1,i.2))
  forward b := if b = u ∨ b = v then
    decide (W.pos (a,!e) < W.pos (c,true)) == e else W.forward b

/-- Both possible fresh crossings have one end near the old remote
endpoint and another near the chord's second endpoint. -/
theorem chordPullPosition_centers (W : GPVPositionedWord) (a c : ℕ)
    (e pairing : Bool) (k : Fin 2) (f : Bool) :
    ∃ offset ∈ ({1,3} : Finset ℕ),
      chordPullPosition W.pos a c e pairing (.inr k,f) =
        4 * (if f != decide (W.pos (a,!e) < W.pos (c,true)) then W.pos (a,!e)
          else W.pos (c,true)) + offset := by
  simp only [chordPullPosition]
  split <;> split
  all_goals first | exact ⟨1,by decide,rfl⟩ | exact ⟨3,by decide,rfl⟩

theorem chordPositions_pull (W : GPVPositionedWord) {a c u v : ℕ} {e pairing : Bool}
    {t : Finset ℕ} (ha : a ∉ W.chordLabels) (hu : u ∉ W.chordLabels) (hv : v ∉ W.chordLabels) :
    (W.pull a c e pairing u v t).chordPositions =
      W.chordPositions.map ⟨fun n => 4*n+2,by intro x y h; dsimp at h; omega⟩ := by
  ext n
  simp only [chordPositions,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨⟨b,f⟩,hm,rfl⟩
    have hb : b ∈ W.chordLabels := (Finset.mem_product.mp hm).1
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    have hbu : b ≠ u := fun h => hu (h ▸ hb)
    have hbv : b ≠ v := fun h => hv (h ▸ hb)
    refine ⟨W.pos (b,f),⟨(b,f),hm,rfl⟩,?_⟩
    simp [pull,hbu,hbv,chordPullPosition_passive (a := a) hba]
  · rintro ⟨_,⟨⟨b,f⟩,hm,rfl⟩,rfl⟩
    have hb : b ∈ W.chordLabels := (Finset.mem_product.mp hm).1
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    have hbu : b ≠ u := fun h => hu (h ▸ hb)
    have hbv : b ≠ v := fun h => hv (h ▸ hb)
    exact ⟨(b,f),hm,by simp [pull,hbu,hbv,chordPullPosition_passive (a := a) hba]⟩

theorem gapAt_scaled {V W : GPVPositionedWord}
    (h : V.chordPositions = W.chordPositions.map ⟨fun n => 4*n+2,by intro x y h; dsimp at h; omega⟩)
    (n offset : ℕ) (hoff : 1 ≤ offset ∧ offset ≤ 3)
    (hside : offset ≤ 2 ∨ n ∉ W.chordPositions) :
    V.gapAt (4*n+offset) = W.gapAt n := by
  unfold gapAt
  let f : ℕ ↪ ℕ := ⟨fun n => 4*n+2,by intro x y h; dsimp at h; omega⟩
  have he : (V.chordPositions.filter (· < 4*n+offset)) = (W.chordPositions.filter (· < n)).map f := by
    change V.chordPositions = W.chordPositions.map f at h
    rw [h]
    ext x
    simp only [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hlt⟩
      change 4*b+2 < 4*n+offset at hlt
      refine ⟨b,⟨hb,?_⟩,rfl⟩
      by_contra! hge
      have he : b = n := by omega
      subst b
      rcases hside with hs | hs
      · omega
      · exact hs hb
    · rintro ⟨b,⟨hb,hlt⟩,rfl⟩
      exact ⟨⟨b,hb,rfl⟩,by change 4*b+2 < 4*n+offset; omega⟩
  rw [he,Finset.card_map]

/-- The placed packet satisfies the gap conditions for every subpacket
of the three arrows, for either traversal pairing. -/
theorem pullBranch_of_placement (W : GPVPositionedWord) (ho : W.Ordered)
    {a c u v : ℕ} {e pairing : Bool} {t : Finset ℕ}
    (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hu : u ∉ W.arrows ∪ W.chordLabels) (hv : v ∉ W.arrows ∪ W.chordLabels)
    (ht : t ⊆ {a,u,v}) (he : W.pos (a,e) < W.pos (c,false))
    (hremoteAfterTail : e = false → W.pos (c,false) < W.pos (a,true)) :
    GPVGapWord.PullBranch W.gaps (W.pull a c e pairing u v t).gaps a e
      (W.gapAt (W.pos (c,false))) := by
  let V := W.pull a c e pairing u v t
  have hnot : ∀ b ∈ W.arrows, b ∉ W.chordLabels := by
    intro b hb hc
    have hmem : b ∈ W.arrows ∩ W.chordLabels := Finset.mem_inter.mpr ⟨hb,hc⟩
    simp [ho.1] at hmem
  have hfresh (b : ℕ) (hb : b ∉ W.arrows ∪ W.chordLabels) :
      b ∉ W.arrows ∧ b ∉ W.chordLabels := by simpa using hb
  obtain ⟨hua,huc⟩ := hfresh u hu
  obtain ⟨hva,hvc⟩ := hfresh v hv
  have hpos := W.chordPositions_pull (a := a) (c := c) (e := e) (pairing := pairing)
    (t := t) (hnot a ha) huc hvc
  have hgapAt (n offset : ℕ) (ho : 1 ≤ offset ∧ offset ≤ 3)
      (hs : offset ≤ 2 ∨ n ∉ W.chordPositions) :
      V.gapAt (4*n+offset) = W.gapAt n := gapAt_scaled hpos n offset ho hs
  have hold (b : ℕ) (hb : b ∈ W.arrows ∨ b ∈ W.chordLabels) :
      b ≠ u ∧ b ≠ v := by
    refine ⟨fun h => hu (Finset.mem_union.mpr (h ▸ hb)),fun h => hv (Finset.mem_union.mpr (h ▸ hb))⟩
  have hp (b : ℕ) (hb : b ∈ W.arrows ∨ b ∈ W.chordLabels) (f : Bool)
      (hne : (b,f) ≠ (a,e)) : V.pos (b,f) = 4*W.pos (b,f)+2 := by
    have ⟨hbu,hbv⟩ := hold b hb
    have hne' : ¬ (b = a ∧ f = e) := fun h => hne (Prod.ext h.1 h.2)
    simp [V,pull,hbu,hbv,chordPullPosition,hne']
  have hforward (b : ℕ) (hb : b ∈ W.arrows) : V.forward b = W.forward b := by
    have ⟨hbu,hbv⟩ := hold b (Or.inl hb)
    simp [V,pull,hbu,hbv]
  have hcutPos : V.pos (c,false) = 4*W.pos (c,false)+2 := by
    apply hp c (Or.inr hc)
    intro h
    have hc' : c = a := congrArg Prod.fst h
    exact hnot a ha (hc' ▸ hc)
  have hcutGap : V.gapAt (V.pos (c,false)) = W.gapAt (W.pos (c,false)) := by
    rw [hcutPos,hgapAt _ _ (by decide) (Or.inl (by decide))]
  have hgtafter (n : ℕ) (hn : V.pos (c,false) < n) :
      W.gapAt (W.pos (c,false)) < V.gapAt n := by
    rw [← hcutGap]
    exact V.gapAt_lt_of_chord_between (V.chordPosition_mem hc false) le_rfl hn
  have hremote : W.pos (a,!e) ∉ W.chordPositions := by
    intro hh
    obtain ⟨⟨b,f⟩,hb,heq⟩ := Finset.mem_image.mp hh
    have hb' : b ∈ W.chordLabels := (Finset.mem_product.mp hb).1
    have h' : b = a := congrArg Prod.fst
      ((show Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} from ho.2.1)
        (x₁ := (b,f)) (x₂ := (a,!e)) (Or.inr hb') (Or.inl ha) heq)
    exact hnot a ha (h' ▸ hb')
  have hlate := ho.2.2 c (Or.inr hc)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change W.chordLabels.image (fun b => V.gapAt (V.pos (b,false))) =
      W.chordLabels.image (fun b => W.gapAt (W.pos (b,false)))
    apply Finset.image_congr
    intro b hb
    have hne : (b,false) ≠ (a,e) := by
      intro h
      have hb' : b = a := congrArg Prod.fst h
      exact hnot a ha (hb' ▸ hb)
    change V.gapAt (V.pos (b,false)) = W.gapAt (W.pos (b,false))
    rw [hp b (Or.inr hb) false hne,hgapAt _ _ (by decide) (Or.inl (by decide))]
  · intro b hba hb
    refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hba,hb⟩)),hforward b hb,fun f => ?_⟩
    change V.gapAt (V.pos (b,f)) = W.gapAt (W.pos (b,f))
    rw [hp b (Or.inl hb) f (fun h => hba (congrArg Prod.fst h)),
      hgapAt _ _ (by decide) (Or.inl (by decide))]
  · intro _
    refine ⟨hforward a ha,hgtafter _ ?_,?_⟩
    · have ⟨hau,hav⟩ := hold a (Or.inl ha)
      rw [hcutPos]
      show _ < V.pos (a,e)
      simp [V,pull,hau,hav,chordPullPosition_moves_pivot]
    · change V.gapAt (V.pos (a,!e)) = W.gapAt (W.pos (a,!e))
      rw [hp a (Or.inl ha) _ (fun h => by have hh := congrArg Prod.snd h; cases e <;> simp at hh),
        hgapAt _ _ (by decide) (Or.inl (by decide))]
  · intro b hb hbW
    have hbu : b = u ∨ b = v := by
      have ht' := ht ((Finset.mem_union.mp hb).resolve_left
        (fun hh => hbW (Finset.mem_of_mem_erase hh)))
      simpa [show b ≠ a from fun h => hbW (h ▸ ha)] using ht'
    have hfor : V.forward b = (decide (W.pos (a,!e) < W.pos (c,true)) == e) := by
      simp [V,pull,hbu]
    have hpositions (f : Bool) : ∃ offset : ℕ, (offset = 1 ∨ offset = 3) ∧
        V.pos (b,f) = 4 * (if f != decide (W.pos (a,!e) < W.pos (c,true))
          then W.pos (a,!e) else W.pos (c,true)) + offset := by
      have hh (k : Fin 2) := W.chordPullPosition_centers a c e pairing k f
      by_cases h : b = u
      · simpa [V,pull,h] using hh 0
      · have hh' := hbu.resolve_left h
        have hne : v ≠ u := by rwa [hh'] at h
        simpa [V,pull,hh',hne] using hh 1
    refine ⟨fun f => ?_,?_,?_⟩
    · obtain ⟨o,hoff,hoeq⟩ := hpositions f
      split at hoeq
      · apply Or.inl
        change V.gapAt (V.pos (b,f)) = W.gapAt (W.pos (a,!e))
        rw [hoeq,hgapAt _ _ (by omega) (Or.inr hremote)]
      · exact Or.inr (hgtafter (V.pos (b,f)) (by rw [hcutPos,hoeq]; omega))
    · apply hgtafter (V.pos (b,true))
      obtain ⟨o,hoff,hoeq⟩ := hpositions true
      rw [hcutPos,hoeq]
      cases ee : e
      · simp only [Bool.not_false]
        have hremote := hremoteAfterTail ee
        by_cases h : W.pos (a,true) < W.pos (c,true)
        · simp [h]
          omega
        · simp [h]
          omega
      · have hs : W.pos (a,false) < W.pos (c,true) := by
          have hfirst := ho.2.2 a (Or.inl ha)
          simp only [ee] at he
          omega
        simp [hs]
        omega
    · intro ee
      have hs : W.pos (a,false) < W.pos (c,true) := by
        have hfirst := ho.2.2 a (Or.inl ha)
        simp only [ee] at he
        omega
      change V.forward b = true
      simp [hfor,ee,hs]

theorem earlier_placed_pull (W : GPVPositionedWord) (ho : W.Ordered)
    {d a c u v : ℕ} {e pairing : Bool} {t : Finset ℕ}
    (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hu : u ∉ W.arrows ∪ W.chordLabels) (hv : v ∉ W.arrows ∪ W.chordLabels)
    (ht : t ⊆ {a,u,v})
    (he : W.pos (a,e) < W.pos (c,false))
    (hbetween : ∀ b, b ∈ W.arrows ∨ b ∈ W.chordLabels → ∀ f : Bool,
      ¬ (W.pos (a,e) < W.pos (b,f) ∧ W.pos (b,f) < W.pos (c,false)))
    (hfirst : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n) :
    GPVGapWord.Earlier d (W.pull a c e pairing u v t).gaps W.gaps :=
  GPVGapWord.earlier_pull
    (W.first_pull_at_predecessor ho ha hc he hbetween hfirst)
    (W.pullBranch_of_placement ho ha hc hu hv ht he (fun ee => by
      subst e
      have hend := ho.2.2 a (Or.inl ha)
      have hne : W.pos (a,true) ≠ W.pos (c,false) := by
        intro hh
        have h' : a = c := congrArg Prod.fst
          ((show Set.InjOn W.pos {i | i.1 ∈ W.arrows ∨ i.1 ∈ W.chordLabels} from ho.2.1)
        (x₁ := (a,true)) (x₂ := (c,false)) (Or.inl ha) (Or.inr hc) hh)
        subst c
        have hm := Finset.mem_inter.mpr ⟨ha,hc⟩
        simp [ho.1] at hm
      have hnot := hbetween a (Or.inl ha) true
      omega))

end GPVPositionedWord
end
end KnotRemanence
