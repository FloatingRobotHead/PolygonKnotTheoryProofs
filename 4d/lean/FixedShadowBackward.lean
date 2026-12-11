import OrientedBackwardValue
namespace KnotRemanence.Oriented.BackwardValue

open GPVPositionedWord GPVPositionedWord.BackwardSplit
open Set
noncomputable section

variable {A : Type*} [DecidableEq A]

/-- Outside the chosen list, a corner leaves the old mark in place. -/
theorem resolveCube_unlisted (l : List A) (D : MixedGauss A) (b : Cube l.length)
    (j : A) (h : j ∉ l) : (MixedGauss.resolveCube l D b).mark j = D.mark j := by
  induction l generalizing D with
  | nil => rfl
  | cons a l ih =>
    have hj : j ≠ a := fun eq => h (eq ▸ List.mem_cons_self)
    have hl : j ∉ l := fun hm => h (List.mem_cons_of_mem _ hm)
    change (MixedGauss.resolveCube l _ _).mark j = _
    rw [ih _ _ hl]
    exact Function.update_of_ne hj _ _

/-- At a listed index the corner resolves that crossing with the positive
bit when the cube coordinate is false. No other coordinate changes it. -/
theorem resolveCube_listed (l : List A) (hn : l.Nodup) (D : MixedGauss A)
    (b : Cube l.length) (i : Fin l.length) :
    (MixedGauss.resolveCube l D b).mark (l.get i) =
      (D.mark (l.get i)).map (fun m => m.resolve (!(b i))) := by
  induction l generalizing D with
  | nil => exact i.elim0
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    refine Fin.cases ?_ (fun k => ?_) i
    · change (MixedGauss.resolveCube l (D.resolve a (!(b 0))) _).mark a = _
      rw [resolveCube_unlisted _ _ _ _ ha]
      exact Function.update_self _ _ _
    · have hne : l.get k ≠ a := fun h => ha (h ▸ List.get_mem l k)
      change (MixedGauss.resolveCube l (D.resolve a (!(b 0))) _).mark (l.get k) = _
      rw [ih hl]
      have eq : (D.resolve a (!(b 0))).mark (l.get k) = D.mark (l.get k) :=
        Function.update_of_ne hne _ _
      rw [eq]
      rfl

private def overFirst : Option GaussMark → Bool
  | some (.arrow dir _) => dir
  | _ => false

private def chordSign : Option GaussMark → Bool
  | some (.chord s) => s
  | _ => false

/-- The height bit refers to the shadow's raw branch names. The Gauss
direction refers to the first visit along the based traversal. -/
def rawBit {n : ℕ} (S : OneHole.PeriodicShadow n) (j : Fin n) (over : Bool) : Bool :=
  if S.visit (j,false) < S.visit (j,true) then over else !over

private theorem raw_resolve_bit {n : ℕ} (S : OneHole.PeriodicShadow n) (j : Fin n) (s b : Bool) :
    rawBit S j (overFirst (some ((GaussMark.chord s).resolve (!b)))) =
      Bool.xor b (rawBit S j s) := by
  unfold rawBit
  split <;> cases s <;> cases b <;> rfl

def heightBits {n : ℕ} (S : OneHole.PeriodicShadow n) (L : A ≃ Fin n)
    (D : MixedGauss A) (j : Fin n) : Bool :=
  rawBit S j (overFirst (D.mark (L.symm j)))

/-- Actual closed curves with the canonical interpolating heights on the
given projection. Singular diagrams are used only through their resolutions. -/
def closeOnShadow {n : ℕ} (S : OneHole.PeriodicShadow n) (L : A ≃ Fin n)
    (D : MixedGauss A) : Curve := closedSource 1 0 (S.lift (heightBits S L D))

private def orientedShadowCube {n m : ℕ} (S : OneHole.PeriodicShadow n)
    (mark : Fin m ↪ Fin n) (bg : Cube n) : ClosedCrossingCube m :=
  let C := S.cube mark bg
  ⟨C.count,C.shadow,C.periodic,C.smooth,C.regular,C.visit,C.inPeriod,C.distinctVisits,
   C.paired,C.transverse,C.complete,C.mark,C.height,C.heightPeriodic,C.heightSmooth,
   C.switched,C.fixedOver,C.fixed⟩

/-- Construct the entire corner comparison from one complete smooth shadow
and one labelling. The marked injection, independent axis flips, and fixed
background are determined from the diagram. -/
theorem fixedShadow_fits [Fintype A] {n d : ℕ} (S : OneHole.PeriodicShadow n)
    (L : A ≃ Fin n) (D : MixedGauss A) (len : D.chords.toList.length = d+1) :
    FitsOrderCube (signedSystem d) (closeOnShadow S L) SameOrientedType D len := by
  let l := D.chords.toList
  let index (i : Fin (d+1)) := l.get (Fin.cast len.symm i)
  have inj : Function.Injective index :=
    (List.nodup_iff_injective_get.mp D.chords.nodup_toList).comp (finCongr len).symm.injective
  let mark : Fin (d+1) ↪ Fin n := ⟨fun i => L (index i),L.injective.comp inj⟩
  let mask : Cube (d+1) := fun i => rawBit S (mark i) (chordSign (D.mark (index i)))
  let bg := heightBits S L D
  refine ⟨⟨orientedShadowCube S mark bg,mask⟩,fun b => ?_⟩
  have bits : heightBits S L (MixedGauss.resolveCube l D (fun i => b (Fin.cast len i))) =
      OneHole.PeriodicShadow.faceBits mark (fun i => Bool.xor (b i) (mask i)) bg := by
    funext j
    by_cases hj : j ∈ range mark
    · obtain ⟨i,rfl⟩ := hj
      rw [OneHole.PeriodicShadow.marked]
      have hm := resolveCube_listed l D.chords.nodup_toList D (fun i => b (Fin.cast len i))
        (Fin.cast len.symm i)
      have hm' : (MixedGauss.resolveCube l D (fun i => b (Fin.cast len i))).mark (index i) =
          (D.mark (index i)).map (fun m => m.resolve (!(b i))) := by simpa [index] using hm
      have hin : index i ∈ D.chords := Finset.mem_toList.mp (List.get_mem l _)
      obtain ⟨s,hs⟩ := MixedGauss.mem_chords.mp hin
      have back : L.symm (mark i) = index i := L.symm_apply_apply _
      simp only [heightBits,back,hm',hs,Option.map_some,mask,chordSign]
      exact raw_resolve_bit S _ s _
    · rw [OneHole.PeriodicShadow.unmarked _ _ _ hj]
      have hn : L.symm j ∉ l := by
        intro h
        obtain ⟨k,hk⟩ := List.mem_iff_get.mp h
        apply hj
        refine ⟨Fin.cast len k,?_⟩
        change L (l.get (Fin.cast len.symm (Fin.cast len k))) = j
        simpa using (congrArg L hk).trans (L.apply_symm_apply j)
      exact congrArg (fun m => rawBit S j (overFirst m)) (resolveCube_unlisted _ _ _ _ hn)
  change SameOrientedType (closedSource 1 0 (S.lift _)) (closedSource 1 0 (S.lift _))
  rw [bits]
  exact same_of_ambient (ambientRelated_refl _)

/-- The chosen backward step preserves the centered invariant evaluated on
this shadow's closed resolutions. The theorem constructs all cutoff corners
internally, including if the pivot uses the opposite height convention. -/
theorem fixedShadow_backward_value {G : Type*} [AddCommGroup G] {d n : ℕ}
    (v : Curve → G) (inv : Invariant v) (ord : HasOrder (system d) v)
    (W : GPVPositionedWord) (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) (hf : ∀ k, W.BadPosition k → W.pos (a,false) ≤ k)
    (budget : W.chordLabels.card ≤ d) (all : Bool)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n) :
    let value := extended (fun J => v J - v unknot)
    let F := wordValue W (value ∘ closeOnShadow S L)
    readArrowStep F d all pairing W ho sg a = F W sg :=
  centered_backward_value v inv ord W ho sg ha hb hf budget all pairing _
    (fun _ len => fixedShadow_fits S L _ len)

end
end KnotRemanence.Oriented.BackwardValue
