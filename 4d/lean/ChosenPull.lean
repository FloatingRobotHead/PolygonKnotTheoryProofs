import GeometricPullValue
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.BackwardSplit GPVPositionedWord.ChordSplit
noncomputable section

def child (W : GPVPositionedWord) (sg : ℕ → Bool) (a c : ℕ) (e : Bool) :=
  branch W a c e (PullRule.pairing sg a c e) (packet W a)

def childSigns (W : GPVPositionedWord) (sg : ℕ → Bool) (c : ℕ) (e : Bool) :=
  branchSigns W sg (PullRule.firstSign e (sg c)) (PullRule.secondSign e (sg c))

theorem chosen_child {W : GPVPositionedWord} (ho : W.Ordered) {a c : ℕ} {e : Bool}
    (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels) (hb : W.pos (a,e) < W.pos (c,false))
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬ (W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false)))
    (hf : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n) (d : ℕ) (sg : ℕ → Bool) :
    let R := reduction d false (fun _ => crossingCoeff sg) (fun _ => PullRule.pairing sg)
    (R.step ⟨W,ho⟩).map (fun x => (x.1,x.2.val)) = [(1,child W sg a c e)] := by
  dsimp only
  rw [reduction_step_of_firstMove (.chord a c e ha hc hb hi hf)]
  simp [FirstMove.branches,packetChoices,child,branch,packet]
  ext q
  simp
  exact Subtype.ext (Finset.mem_singleton.mp q.property)

/-- For the actual classical reducer, every output has coefficient one and
is the displayed geometric child. Its signed value agrees with the parent's
for every abelian-group-valued oriented invariant. -/
theorem chosen_pull_value {G : Type*} [AddCommGroup G] {n m : ℕ}
    (v : Curve → G) (inv : Invariant v) {W : GPVPositionedWord} (ho : W.Ordered) {a c : ℕ} {e : Bool}
    (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels) (hb : W.pos (a,e) < W.pos (c,false))
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬ (W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false)))
    (hf : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n) (d : ℕ) (sg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (T : OneHole.PeriodicShadow m)
    (L : W.ActiveLabel ≃ Fin n) (M : (child W sg a c e).ActiveLabel ≃ Fin m)
    (C : PullChart W (child W sg a c e) sg (childSigns W sg c e) S T L M) :
    let R := reduction d false (fun _ => crossingCoeff sg) (fun _ => PullRule.pairing sg)
    (∀ b ∈ R.step ⟨W,ho⟩, b.1 = 1 ∧ b.2.val = child W sg a c e) ∧
    ((R.step ⟨W,ho⟩).map (fun b => b.1 • value v (child W sg a c e) (childSigns W sg c e) T M)).sum =
      value v W sg S L := by
  dsimp only
  have single := chosen_child ho ha hc hb hi hf d sg
  have good : (child W sg a c e).Ordered := W.pull_ordered ho ha hc
    (W.fresh_not_mem 0) (W.fresh_not_mem 1) (by omega) (Finset.Subset.refl _) hb
    (fun h => by subst e; exact ho.tail_remote_after ha hc hb hi)
  constructor
  · intro b h
    have mem := List.mem_map_of_mem (f := fun x : ℤ × OrderedWord => (x.1,x.2.val)) h
    rw [single,List.mem_singleton] at mem
    exact ⟨congrArg Prod.fst mem,congrArg Prod.snd mem⟩
  · let F := fun b : ℤ × GPVPositionedWord => b.1 • value v (child W sg a c e) (childSigns W sg c e) T M
    have eval := congrArg (fun l => (l.map F).sum) single
    simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,F,one_zsmul] at eval
    exact eval.trans (chart_value v inv ho good rfl C).symm

end
end KnotRemanence.Oriented.PullValue
