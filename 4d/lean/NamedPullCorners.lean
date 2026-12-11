import PullChildLabels
import SortedStripPull
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open GPVPositionedWord GPVPositionedWord.ChordSplit GPVPositionedWord.BackwardSplit
open BackwardValue PullValue
noncomputable section

variable {n m : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}

private def dir (W : GPVPositionedWord) (sg p : ℕ → Bool) (a : ℕ) :=
  if a∈W.arrows then W.forward a else p a == sg a

private theorem bits_dir {W : GPVPositionedWord} (sg p : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n) (i : Fin n)
    (early : S.visit (i,false)<S.visit (i,true)) :
    bits W sg S L p i = dir W sg p (L.symm i).val := by
  unfold bits heightBits rawBit
  rw [ite_eq_left early]
  by_cases h : (L.symm i).val∈W.arrows
  · simp [resolvedBy,mixed,dir,h,GaussMark.resolve]
    rfl
  · simp [resolvedBy,mixed,dir,h,GaussMark.resolve]
    rfl

variable {W : GPVPositionedWord} {sg : ℕ → Bool} {L : W.ActiveLabel ≃ Fin n}
variable {a c : ℕ} (ha : a∈W.arrows) (e : Bool)

include ha in
private theorem dir_child_old (k : W.ActiveLabel) (p : ℕ → Bool) :
    dir (child W sg a c e) (childSigns W sg c e) p k.val = dir W sg p k.val := by
  have u : k.val≠W.fresh := fun h => W.fresh_not_mem 0 (h ▸ k.property)
  have v : k.val≠W.fresh+1 := fun h => W.fresh_not_mem 1 (h ▸ k.property)
  have status : (k.val∈(child W sg a c e).arrows) ↔ k.val∈W.arrows := by
    change k.val∈W.arrows.erase a ∪ packet W a ↔ _
    simp only [Finset.mem_union,Finset.mem_erase,packet,Finset.mem_insert,Finset.mem_singleton]
    by_cases eq : k.val=a
    · simp [eq,ha]
    · simp [eq,u,v]
  simp only [dir,status]
  by_cases old : k.val∈W.arrows
  · simp [old,child,ChordSplit.branch,GPVPositionedWord.pull,u,v]
  · simp [old,childSigns,branchSigns,FreshPackets.pullSign,u,v]

private theorem dir_child_fresh (p : ℕ → Bool) (b : Bool) :
    dir (child W sg a c e) (childSigns W sg c e) p (if b then W.fresh+1 else W.fresh) =
      (decide (W.pos (a,!e)<W.pos (c,true)) == e) := by
  cases b <;> simp [dir,child,ChordSplit.branch,GPVPositionedWord.pull,packet]

variable (B : E.CleanBox) (K : Scale E.a E.b B.width)

theorem named_bits_transport {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4)
    (D : Display W sg S L) (ow : W.Ordered) (hi : (L.symm E.i).val=a) (hj : (L.symm E.j).val=c)
    (he : E.e=e) (forward : W.forward a=true)
    (sorted : ∀ j, (roleShadow B K hr hw hs).visit (j,false)<(roleShadow B K hr hw hs).visit (j,true))
    (p : ℕ → Bool) :
    let T := roleShadow B K hr hw hs
    let M := childShadowIndex W sg ha c e L E
    bits (child W sg a c e) (childSigns W sg c e) T M p =
      fun j => flipBit (roleMask E j) (transportedBits E (bits W sg S L p) j) := by
  let N := Fintype.equivFinOfCardEq (card_pull_label E)
  let T := roleShadow B K hr hw hs
  let M := childShadowIndex W sg ha c e L E
  let σ := bits W sg S L p
  have early (j : Fin n) : S.visit (j,false)<S.visit (j,true) := by
    have h := (D.order (L.symm j) (L.symm j) false true).mp
      (ow.2.2 _ (Finset.mem_union.mp (L.symm j).property))
    simpa using h
  have σat (j : Fin n) : σ j=dir W sg p (L.symm j).val := bits_dir sg p S L j (early j)
  have pivot : σ E.i=true := by rw [σat,hi]; simp [dir,ha,forward]
  have earlier : (W.pos (a,!e)<W.pos (c,true)) ↔ E.remote<E.other := by
    simpa only [Selected.remote,Selected.other,hi,hj,he,Equiv.apply_symm_apply] using D.order (L.symm E.i) (L.symm E.j) (!E.e) true
  funext j
  obtain ⟨k,rfl⟩ := N.surjective j
  change bits _ _ T M p (N k) = flipBit (roleMask E (N k)) (transportedBits E σ (N k))
  rw [bits_dir _ _ T M _ (sorted _)]
  have label : M.symm (N k)=geometricChildNames W sg ha c e L k := by
    change (geometricChildNames (E:=E) W sg ha c e L) (N.symm (N k))=_
    rw [N.symm_apply_apply]
  rw [label]
  have flip : roleMask E (N k) = roleFlip E k := by unfold roleMask; exact congrArg _ (N.symm_apply_apply k)
  have bit : transportedBits E σ (N k) = transportedBit E σ k := by unfold transportedBits; exact congrArg _ (N.symm_apply_apply k)
  rw [flip,bit]
  cases k with
  | inl k =>
    rw [geometricChildNames_old,dir_child_old ha e,←σat]
    rfl
  | inr k =>
    cases k with
    | none =>
      rw [geometricChildNames_pivot,dir_child_old ha e,←σat]
      change σ E.i = flipBit (!E.e) ((!E.e) != σ E.i)
      cases E.e <;> cases σ E.i <;> rfl
    | some b =>
      rw [geometricChildNames_fresh,dir_child_fresh e,show decide (W.pos (a,!e)<W.pos (c,true)) = decide (E.remote<E.other) from
        by simp only [earlier]]
      change (_ == e) = flipBit (!(decide (E.remote < E.other))) ((!E.e) != σ E.i)
      rw [he,pivot]
      cases decide (E.remote<E.other) <;> cases e <;> rfl

/-- Every named resolution, with the old crossing names and signed child
bits used by the reducer, has the same actual knot type after the pull. -/
theorem named_corner_transport {ρ : ℝ} (hr : 0<ρ) (hw : ρ<B.width) (hs : ρ<1/4)
    (D : Display W sg S L) (ow : W.Ordered) (hi : (L.symm E.i).val=a) (hj : (L.symm E.j).val=c)
    (he : E.e=e) (forward : W.forward a=true)
    (sorted : ∀ j, (roleShadow B K hr hw.le hs.le).visit (j,false)<(roleShadow B K hr hw.le hs.le).visit (j,true))
    (p : ℕ → Bool) :
    let T := roleShadow B K hr hw.le hs.le
    let M := childShadowIndex W sg ha c e L E
    AmbientRelated (closedSource 1 0 (S.lift (bits W sg S L p)))
      (closedSource 1 0 (T.lift (bits (child W sg a c e) (childSigns W sg c e) T M p))) := by
  dsimp only
  rw [named_bits_transport ha e B K hr hw.le hs.le D ow hi hj he forward sorted p]
  exact role_corner_transport B K hr hw hs _

/-- The complete signed singular evaluation agrees on the reducer's exact
child, using only its geometric visit order in addition to source data. -/
theorem named_child_value {G : Type*} [AddCommGroup G] (v : Curve → G) (inv : Invariant v)
    {ρ : ℝ} (hr : 0<ρ) (hw : ρ<B.width) (hs : ρ<1/4) (D : Display W sg S L)
    (ow : W.Ordered) (oc : (child W sg a c e).Ordered)
    (hi : (L.symm E.i).val=a) (hj : (L.symm E.j).val=c) (he : E.e=e) (forward : W.forward a=true)
    (sorted : ∀ j, (roleShadow B K hr hw.le hs.le).visit (j,false)<(roleShadow B K hr hw.le hs.le).visit (j,true)) :
    value v W sg S L =
      value v (child W sg a c e) (childSigns W sg c e)
        (roleShadow B K hr hw.le hs.le) (childShadowIndex W sg ha c e L E) := by
  have vc : Invariant (fun J => v J-v unknot) :=
    fun K J hK same => congrArg (fun z => z-v unknot) (inv K J hK same)
  unfold value
  rw [wordValue_named W ow, wordValue_named (child W sg a c e) oc]
  apply congrArg (signedSum _)
  funext p
  exact extended_ambient _ vc (named_corner_transport ha e B K hr hw hs D ow hi hj he forward sorted p)

end
end KnotRemanence.Oriented.EdgeStrip.Selected
