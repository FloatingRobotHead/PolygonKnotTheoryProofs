import RealizedSignedShadow
namespace KnotRemanence.Oriented.PullValue
open Set
open GPVPositionedWord
noncomputable section

/-- The open segment of the parameter circle chosen by the reducer is
disjoint in projection from every other parameter, before a chart is chosen.
This uses completeness of the displayed crossings. -/
theorem selected_arc_unique {W : GPVPositionedWord} {sg : ℕ → Bool} {n : ℕ}
    {S : OneHole.PeriodicShadow n} {L : W.ActiveLabel ≃ Fin n} (D : Display W sg S L)
    {a c : ℕ} {e : Bool} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬ (W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false))) :
    let A : W.ActiveLabel := ⟨a,Finset.mem_union_left _ ha⟩
    let C : W.ActiveLabel := ⟨c,Finset.mem_union_right _ hc⟩
    ∀ s ∈ Ioo (S.visit (L A,e)) (S.visit (L C,false)), ∀ t ∈ Ico (0:ℝ) 1,
      S.curve s = S.curve t → s = t := by
  intro A C s hs t ht eq
  by_contra ne
  have per : s ∈ Ico (0:ℝ) 1 := ⟨(S.inPeriod (L A,e)).1.trans hs.1.le,
    hs.2.trans (S.inPeriod (L C,false)).2⟩
  obtain ⟨j,b,atS,_⟩ := S.complete s per t ht ne eq
  let i := L.symm j
  have cut : S.visit (L i,b) = s := by simpa [i] using atS.symm
  exact hi i.val (Finset.mem_union.mp i.property) b
    ⟨(D.order A i e b).mpr (cut ▸ hs.1),(D.order i C b false).mpr (cut ▸ hs.2)⟩

/-- Quantitative room around any compact interior portion of the selected
arc, away from any disjoint compact set of other parameter values. The
radius is extracted from the actual curve, without a genericity hypothesis. -/
theorem selected_arc_clearance {W : GPVPositionedWord} {sg : ℕ → Bool} {n : ℕ}
    {S : OneHole.PeriodicShadow n} {L : W.ActiveLabel ≃ Fin n} (D : Display W sg S L)
    {a c : ℕ} {e : Bool} (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
    (hi : ∀ k, k ∈ W.arrows ∨ k ∈ W.chordLabels → ∀ f : Bool,
       ¬ (W.pos (a,e) < W.pos (k,f) ∧ W.pos (k,f) < W.pos (c,false)))
    (K B : Set ℝ) (hK : IsCompact K) (hB : IsCompact B) (hb : B ⊆ Icc (0:ℝ) 1)
    (disj : Disjoint K B)
    (inside : K ⊆ Ioo (S.visit (L ⟨a,Finset.mem_union_left _ ha⟩,e))
      (S.visit (L ⟨c,Finset.mem_union_right _ hc⟩,false))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, ∀ t ∈ B, ε ≤ dist (S.curve s) (S.curve t) := by
  have unique := selected_arc_unique D ha hc hi
  have sep {s t} (hs : s ∈ K) (ht : t ∈ B) : S.curve s ≠ S.curve t := by
    intro eq
    by_cases edge : t = 1
    · subst t
      have at0 : S.curve 1 = S.curve 0 := by simpa using S.periodic 0
      have same := unique s (inside hs) 0 ⟨le_rfl,zero_lt_one⟩ (eq.trans at0)
      have above := (inside hs).1
      have lo := (S.inPeriod (L ⟨a,Finset.mem_union_left _ ha⟩,e)).1
      linarith
    · have same := unique s (inside hs) t ⟨(hb ht).1,lt_of_le_of_ne (hb ht).2 edge⟩ eq
      exact Set.disjoint_left.mp disj hs (same ▸ ht)
  let F := fun x : ℝ × ℝ => dist (S.curve x.1) (S.curve x.2)
  have cont : Continuous F := (S.smooth.continuous.comp continuous_fst).dist (S.smooth.continuous.comp continuous_snd)
  by_cases ne : (K ×ˢ B).Nonempty
  · obtain ⟨⟨x,y⟩,hit,minimal⟩ := (hK.prod hB).exists_isMinOn ne cont.continuousOn
    exact ⟨F (x,y),dist_pos.mpr (sep hit.1 hit.2),fun s hs t ht => minimal (show (s,t) ∈ K ×ˢ B from ⟨hs,ht⟩)⟩
  · refine ⟨1,zero_lt_one,fun x hx y hy => ?_⟩
    exact (ne ⟨(x,y),hx,hy⟩).elim

end
end KnotRemanence.Oriented.PullValue
