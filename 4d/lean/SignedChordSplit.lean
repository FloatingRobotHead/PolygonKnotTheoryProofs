module

public import FreshPullPackets
public import PositionedMoveSelection
@[expose] public section
namespace KnotRemanence.GPVPositionedWord.ChordSplit
open Finset FreshPackets
noncomputable section

/-- Signed positioned words represent the same diagram if their active labels
can be matched preserving signed marks and the order of every endpoint pair. -/
abbrev State := GPVPositionedWord × (ℕ → Bool)

structure Iso (X Y : State) where
  labels : X.1.ActiveLabel ≃ Y.1.ActiveLabel
  mark : ∀ i, (X.1.mixed X.2).mark i = (Y.1.mixed Y.2).mark (labels i)
  before : ∀ i j e f, (X.1.mixed X.2).before (i,e) (j,f) =
    (Y.1.mixed Y.2).before (labels i,e) (labels j,f)

def diagramSetoid : Setoid State where
  r X Y := Nonempty (Iso X Y)
  iseqv := ⟨fun _ => ⟨⟨Equiv.refl _,fun _ => rfl,fun _ _ _ _ => rfl⟩⟩,
    fun ⟨e⟩ => ⟨⟨e.labels.symm,fun i => by simpa using (e.mark (e.labels.symm i)).symm,
      fun i j a b => by simpa using (e.before (e.labels.symm i) (e.labels.symm j) a b).symm⟩⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨⟨e.labels.trans f.labels,fun _ => (e.mark _).trans (f.mark _),
      fun _ _ _ _ => (e.before _ _ _ _).trans (f.before _ _ _ _)⟩⟩⟩

abbrev SignedDiagram := Quotient diagramSetoid

def term (W : GPVPositionedWord) (sg : ℕ → Bool) : FreeAbelianGroup SignedDiagram :=
  FreeAbelianGroup.of (Quotient.mk diagramSetoid (W,sg))

private theorem term_eq_of_iso {W V : GPVPositionedWord} {sg tg : ℕ → Bool}
    (h : Iso (W,sg) (V,tg)) : term W sg = term V tg :=
  congrArg FreeAbelianGroup.of (Quotient.sound (s := diagramSetoid) ⟨h⟩)

theorem term_eq_of_match {W V : GPVPositionedWord} {sg tg : ℕ → Bool} {r : Equiv.Perm ℕ}
    (h : Match W V sg tg r) : term W sg = term V tg :=
  term_eq_of_iso ⟨h.labels,h.mixed.1,h.mixed.2⟩

def packet (W : GPVPositionedWord) (a : ℕ) : Finset ℕ := {a,W.fresh,W.fresh+1}

def branch (W : GPVPositionedWord) (a c : ℕ) (e pairing : Bool) (q : Finset ℕ) :
    GPVPositionedWord := W.pull a c e pairing W.fresh (W.fresh+1) q

def branchSigns (W : GPVPositionedWord) (sg : ℕ → Bool) (left right : Bool) :=
  pullSign sg W.fresh (W.fresh+1) left right

def expansion (W : GPVPositionedWord) (sg : ℕ → Bool) : FreeAbelianGroup SignedDiagram :=
  ∑ s ∈ W.arrows.powerset, term (W.keepArrows s) sg

private theorem packet_disjoint (W : GPVPositionedWord) (a : ℕ) :
    Disjoint (W.arrows.erase a) (packet W a) := by
  apply disjoint_left.mpr
  intro i hi h
  have ha := mem_union_left W.chordLabels (mem_of_mem_erase hi)
  rcases (show i = a ∨ i = W.fresh ∨ i = W.fresh+1 by simpa [packet] using h) with rfl | rfl | rfl
  · exact (mem_erase.mp hi).1 rfl
  · exact W.fresh_not_mem 0 ha
  · exact W.fresh_not_mem 1 ha

private theorem kept_arrows {W : GPVPositionedWord} {s : Finset ℕ} (hs : s ⊆ W.arrows) :
    (W.keepArrows s).arrows = s := inter_eq_right.mpr hs

private theorem affected_arrows {W : GPVPositionedWord} {t : Finset ℕ} {a : ℕ}
    (ha : a ∈ W.arrows) (ht : t ⊆ W.arrows.erase a) :
    (W.keepArrows (insert a t)).arrows = insert a t :=
  kept_arrows (insert_subset ha (ht.trans (erase_subset _ _)))

/-- Hold the parent's fresh names fixed for this equality. Choosing different
fresh names is handled subsequently by the permutation comparison. -/
private theorem restrict_full_pull {W : GPVPositionedWord} {t q : Finset ℕ} {a c : ℕ}
    {e pairing : Bool} (ha : a ∈ W.arrows) (ht : t ⊆ W.arrows.erase a) (hq : q ⊆ packet W a) :
    (branch W a c e pairing (packet W a)).keepArrows (t ∪ q) =
      (W.keepArrows (insert a t)).pull a c e pairing W.fresh (W.fresh+1) q := by
  have hat : a ∉ t := fun hh => (mem_erase.mp (ht hh)).1 rfl
  have he : ((W.keepArrows (insert a t)).arrows).erase a = t := by
    rw [affected_arrows ha ht,erase_insert hat]
  have hj : t ∪ q ⊆ W.arrows.erase a ∪ packet W a := union_subset_union ht hq
  have hleft : ((branch W a c e pairing (packet W a)).keepArrows (t ∪ q)).arrows = t ∪ q :=
    kept_arrows hj
  have har := hleft.trans (congrArg (· ∪ q) he.symm)
  unfold branch keepArrows pull at *
  congr 1

/-- The passive term keeps no crossing of the three-arrow packet. Its endpoint
coordinates change by the strictly increasing function n ↦ 4n+2. -/
theorem passive_term {W : GPVPositionedWord} (ho : W.Ordered) {a c : ℕ}
    (ha : a ∈ W.arrows) (e pairing : Bool) (sg : ℕ → Bool) (left right : Bool)
    {t : Finset ℕ} (ht : t ⊆ W.arrows.erase a) :
    term ((branch W a c e pairing (packet W a)).keepArrows t) (branchSigns W sg left right) =
      term (W.keepArrows t) sg := by
  let P := (branch W a c e pairing (packet W a)).keepArrows t
  let V := W.keepArrows t
  have hP : P.arrows = t := kept_arrows (ht.trans subset_union_left)
  have hV : V.arrows = t := kept_arrows (ht.trans (erase_subset _ _))
  have harr : P.arrows = V.arrows := hP.trans hV.symm
  have hch : P.chordLabels = V.chordLabels := rfl
  have hcar : P.arrows ∪ P.chordLabels = V.arrows ∪ V.chordLabels := congrArg₂ (· ∪ ·) harr hch
  let r : P.ActiveLabel ≃ V.ActiveLabel := ⟨fun i => ⟨i.val,hcar ▸ i.property⟩,
      fun i => ⟨i.val,hcar.symm ▸ i.property⟩,fun _ => rfl,fun _ => rfl⟩
  have rid (i : P.ActiveLabel) : (r i).val = i.val := rfl
  have old (i : P.ActiveLabel) : i.val ∈ W.arrows ∪ W.chordLabels ∧ i.val ≠ a := by
    rcases mem_union.mp i.property with h | h
    · have hi := mem_erase.mp (ht (hP.subset h))
      exact ⟨mem_union_left _ hi.2,hi.1⟩
    · exact ⟨mem_union_right _ h,fun eq => ho.separate ha (eq ▸ h)⟩
  have pos (i : P.ActiveLabel) (b : Bool) : P.pos (i.val,b) = 4 * W.pos (i.val,b) + 2 := by
    have hu : i.val ≠ W.fresh := fun he => W.fresh_not_mem 0 (he ▸ (old i).1)
    have hv : i.val ≠ W.fresh+1 := fun he => W.fresh_not_mem 1 (he ▸ (old i).1)
    simp [P,branch,keepArrows,pull,hu,hv,chordPullPosition_passive (old i).2]
  apply term_eq_of_iso
  refine ⟨r,?_,?_⟩
  · intro i
    have hu : i.val ≠ W.fresh := fun he => W.fresh_not_mem 0 (he ▸ (old i).1)
    have hv : i.val ≠ W.fresh+1 := fun he => W.fresh_not_mem 1 (he ▸ (old i).1)
    have hm : i.val ∈ P.arrows ↔ i.val ∈ V.arrows := ⟨fun h => harr.subset h,fun h => harr.symm.subset h⟩
    have hs : branchSigns W sg left right i.val = sg i.val := by simp [branchSigns,pullSign,hu,hv]
    have hf : P.forward i.val = V.forward i.val := by simp [P,V,branch,keepArrows,pull,hu,hv]
    change (if i.val ∈ P.arrows then some (GaussMark.arrow (P.forward i.val) (branchSigns W sg left right i.val))
      else some (GaussMark.chord (branchSigns W sg left right i.val))) =
      (if i.val ∈ V.arrows then some (GaussMark.arrow (V.forward i.val) (sg i.val))
      else some (GaussMark.chord (sg i.val)))
    simp only [hm,hf,hs]
  · intro i j b f
    change decide (P.pos (i.val,b) < P.pos (j.val,f)) =
      decide (W.pos ((r i).val,b) < W.pos ((r j).val,f))
    rw [rid,rid,pos,pos,decide_eq_decide]
    omega

/-- The seven terms recomputed after deleting unrelated arrows are precisely
the seven restrictions of the full parent pull, with multiplicities. -/
theorem affected_sum {W : GPVPositionedWord} {a c : ℕ} (ha : a ∈ W.arrows)
    (e pairing : Bool) (sg : ℕ → Bool) (left right : Bool) {t : Finset ℕ}
    (ht : t ⊆ W.arrows.erase a) :
    let V := W.keepArrows (insert a t)
    (∑ q ∈ packetChoices true a W.fresh (W.fresh+1),
      term ((branch W a c e pairing (packet W a)).keepArrows (t ∪ q)) (branchSigns W sg left right)) =
      ∑ q ∈ packetChoices true a V.fresh (V.fresh+1),
        term (branch V a c e pairing q) (branchSigns V sg left right) := by
  let V := W.keepArrows (insert a t)
  let r := pairPerm V.fresh (V.fresh+1) W.fresh (W.fresh+1)
  have hav : a ∈ V.arrows := mem_inter.mpr ⟨ha,mem_insert_self _ _⟩
  have inc : V.arrows ∪ V.chordLabels ⊆ W.arrows ∪ W.chordLabels :=
    union_subset_union inter_subset_left (Subset.refl _)
  have inside : a ∈ V.arrows ∪ V.chordLabels := mem_union_left _ hav
  have ra : r a = a := pairPerm_fixed (fun he => V.fresh_not_mem 0 (he ▸ inside))
    (fun he => V.fresh_not_mem 1 (he ▸ inside))
    (fun he => W.fresh_not_mem 0 (he ▸ inc inside))
    (fun he => W.fresh_not_mem 1 (he ▸ inc inside))
  have rz : r V.fresh = W.fresh := pairPerm_left (by omega) (by omega)
  have rw' : r (V.fresh+1) = W.fresh+1 := pairPerm_right _ _ _ _
  have opts := packetChoices_image r ra rz rw' true
  dsimp only
  rw [← opts, sum_image (Finset.image_injective r.injective).injOn]
  apply sum_congr rfl
  intro q hq
  have hqp : q.image r ⊆ packet W a := by
    have hm := mem_image_of_mem (Finset.image r) hq
    rw [opts] at hm
    exact mem_packetChoices_subset hm
  rw [restrict_full_pull ha ht hqp]
  apply Eq.symm
  apply term_eq_of_match (r := r)
  exact pull_match hav (V.fresh_not_mem 0) (V.fresh_not_mem 1)
    (fun h => W.fresh_not_mem 0 (inc h)) (fun h => W.fresh_not_mem 1 (inc h))
    (by omega) (by omega) c e pairing sg left right q (mem_packetChoices_subset hq)

/-- The signed chord-pull splitting equation in the free abelian group on
based mixed diagrams. A term with no local arrow is the old passive diagram. -/
theorem chord_pull_split {W : GPVPositionedWord} (ho : W.Ordered) {a c : ℕ} (ha : a ∈ W.arrows)
    (e pairing : Bool) (sg : ℕ → Bool) (left right : Bool) :
    expansion (branch W a c e pairing (packet W a)) (branchSigns W sg left right) =
      ∑ t ∈ (W.arrows.erase a).powerset,
        ((let V := W.keepArrows (insert a t)
          ∑ q ∈ packetChoices true a V.fresh (V.fresh+1),
            term (branch V a c e pairing q) (branchSigns V sg left right)) +
        term (W.keepArrows t) sg) := by
  unfold expansion
  change (∑ s ∈ (W.arrows.erase a ∪ packet W a).powerset, _) = _
  rw [powerset_sum_disjoint_union _ (packet_disjoint W a)]
  apply sum_congr rfl
  intro t ht
  rw [powerset_sum_nonempty_add_empty]
  simp only [union_empty]
  exact congrArg₂ (· + ·) (affected_sum (c := c) ha e pairing sg left right (mem_powerset.mp ht))
    (passive_term ho ha e pairing sg left right (mem_powerset.mp ht))

/-- Evaluate exactly the integer-weighted list returned by the release reducer. -/
def stepValue {G : Type*} [AddCommGroup G] (d : ℕ) (all : Bool)
    (coeff : GPVPositionedWord → ℕ → ℤ) (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (X : OrderedWord) (f : GPVPositionedWord → G) : G :=
  (((reduction d all coeff pairing).step X).map (fun z => z.1 • f z.2.1)).sum

private theorem attach_sum {A G : Type*} [AddCommMonoid G] (s : Finset A) (f : A → G) :
    (s.attach.toList.map (fun z => f z.1)).sum = ∑ t ∈ s, f t := by
  change (s.attach.val.toList.map _).sum = _
  rw [Multiset.sum_map_toList]
  exact Finset.sum_attach s f

theorem chord_stepValue {G : Type*} [AddCommGroup G] {W : GPVPositionedWord}
    (ho : W.Ordered) {a c : ℕ} {e : Bool} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hb : W.pos (a,e) < W.pos (c,false))
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬ (W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false)))
    (hf : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n)
    (d : ℕ) (all : Bool) (coeff : GPVPositionedWord → ℕ → ℤ)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool) (f : GPVPositionedWord → G) :
    stepValue d all coeff pairing ⟨W,ho⟩ f =
      ∑ q ∈ packetChoices all a W.fresh (W.fresh+1),
        f (branch W a c e (pairing W a c e) q) := by
  unfold stepValue
  rw [reduction_step_of_firstMove (.chord a c e ha hc hb hi hf)]
  simp only [FirstMove.branches,List.map_map,Function.comp_def,one_zsmul]
  exact attach_sum (packetChoices all a W.fresh (W.fresh+1)) (fun q => f (branch W a c e (pairing W a c e) q))

/-- Both sides evaluate the actual chosen reduction. Only the choice of the local
chart pairing is required to agree under a restriction retaining the pivot. -/
theorem actual_chord_reduction_split {W : GPVPositionedWord} (ho : W.Ordered)
    {a c : ℕ} {e : Bool} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hb : W.pos (a,e) < W.pos (c,false))
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬ (W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false)))
    (hf : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n)
    (d : ℕ) (coeff : GPVPositionedWord → ℕ → ℤ)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (hp : ∀ t ⊆ W.arrows.erase a, pairing (W.keepArrows (insert a t)) a c e = pairing W a c e)
    (sg : ℕ → Bool) (left right : Bool) :
    stepValue d false coeff pairing ⟨W,ho⟩ (fun P => expansion P (branchSigns W sg left right)) =
      ∑ t ∈ (W.arrows.erase a).powerset,
        ((let V := W.keepArrows (insert a t)
          stepValue d true coeff pairing ⟨V,keepArrows_ordered ho _⟩
            (fun P => term P (branchSigns V sg left right))) + term (W.keepArrows t) sg) := by
  rw [chord_stepValue ho ha hc hb hi hf]
  simp only [packetChoices,Bool.false_eq_true,ite_false,sum_singleton]
  rw [show ({a,W.fresh,W.fresh+1} : Finset ℕ) = packet W a from rfl,
    chord_pull_split ho ha]
  apply sum_congr rfl
  intro t ht
  have hsub := mem_powerset.mp ht
  let V := W.keepArrows (insert a t)
  have ha' : a ∈ V.arrows := mem_inter.mpr ⟨ha,mem_insert_self _ _⟩
  have hi' (k) (hk : k ∈ V.arrows ∨ k ∈ V.chordLabels) :=
    hi k (hk.imp (fun h => (mem_inter.mp h).1) id)
  have hf' (n) (hn : V.BadPosition n) : V.pos (c,false) ≤ n :=
    hf n (badPosition_of_keepArrows _ hn)
  dsimp only
  rw [chord_stepValue (keepArrows_ordered ho _) ha' hc hb hi' hf',hp t hsub]

end
end KnotRemanence.GPVPositionedWord.ChordSplit
