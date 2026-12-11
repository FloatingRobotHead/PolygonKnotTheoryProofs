import TerminalTreePruning
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Set GPVPositionedWord
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool}
variable {D : Drawing W s} {F : Drawing V t} {r : W.chordLabels ≃ V.chordLabels}
variable (C : TreeClock D F r)

structure Partial (s : Finset W.chordLabels) where
  H : AmbientIsotopy ProjectionPlane
  seam : H.homeomorph 1 (D.shadow.curve 0)=F.shadow.curve 0
  edges : ∀ k∈s, ∀ u∈D.incoming k, H.homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u)

namespace Partial
variable {C} {a : Finset W.chordLabels} (P : C.Partial a)

/-- Every partial match identifies exactly the same closed protected set in
the two pictures. This includes the near endpoint of the next leaf. -/
theorem image_forest : P.H.homeomorph 1 '' D.forest a = F.forest (a.image r) := by
  ext q
  constructor
  · rintro ⟨p,atP,rfl⟩
    rcases atP with h|h
    · exact Or.inl ((congrArg _ h).trans P.seam)
    · obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨hj,x,hx,rfl⟩ := Set.mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨r j,mem_iUnion.mpr ⟨Finset.mem_image_of_mem r hj,C.f x,
        (C.incoming_iff j x).mp hx,(P.edges j hj x hx).symm⟩⟩)
  · rintro (h|h)
    · exact ⟨D.shadow.curve 0,Or.inl rfl,P.seam.trans h.symm⟩
    · obtain ⟨k,h⟩ := mem_iUnion.mp h
      obtain ⟨hk,y,hy,rfl⟩ := mem_iUnion.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      let x := C.f.symm y
      have eq : C.f x = y := C.f.apply_symm_apply y
      have hx := (C.incoming_iff j x).mpr (eq.symm ▸ hy)
      refine ⟨D.shadow.curve x, Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,x,hx,rfl⟩⟩),?_⟩
      rw [P.edges j hj x hx,eq]

/-- Compose a protected leaf motion with the matched forest. In particular
the entire previously constructed parameterwise correspondence survives. -/
def attach (k : W.chordLabels) (A : AmbientIsotopy ProjectionPlane)
    (fix : ∀ p∈F.forest (a.image r), A.homeomorph 1 p=p)
    (edge : ∀ u∈D.incoming k, A.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve u)) =
      F.shadow.curve (C.f u)) : C.Partial (insert k a) where
  H := P.H.trans A
  seam := (congrArg (A.homeomorph 1) P.seam).trans (fix _ (Or.inl rfl))
  edges := by
    intro i hi u hu
    rcases Finset.mem_insert.mp hi with h|h
    · subst i; exact edge u hu
    · change A.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve u)) = _
      rw [P.edges i h u hu]
      exact fix _ (Or.inr (mem_iUnion.mpr ⟨r i,mem_iUnion.mpr ⟨Finset.mem_image_of_mem r h,C.f u,
        (C.incoming_iff i u).mp hu,rfl⟩⟩))

theorem clear_next (od : W.Ordered) (of_ : V.Ordered) (td : W.Terminal) (tf : V.Terminal)
    (k : W.chordLabels) (before : ∀ j∈a, chordVisit D j false<chordVisit D k false)
    {u : ℝ} (h : u∈Ioc (D.prev (chordVisit D k false)) (chordVisit D k false)) :
    P.H.homeomorph 1 (D.shadow.curve u)∉F.forest (a.image r) ∧ F.shadow.curve (C.f u)∉F.forest (a.image r) := by
  constructor
  · rw [←P.image_forest]
    rintro ⟨q,hq,eq⟩
    exact D.leaf_clear_forest od td a before h ((P.H.homeomorph 1).injective eq ▸ hq)
  · apply F.leaf_clear_forest of_ tf (a.image r) (k:=r k)
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      rw [←C.visit,←C.visit]
      exact C.mono (before i hi)
    · rw [←C.visit,←C.prev]
      exact ⟨C.mono h.1,C.mono.monotone h.2⟩

end Partial

/-- To align a whole first-visit tree it suffices to extend a partial match
at the earliest missing first visit. The induction does not ask for
compatibility at any future vertex. -/
theorem initial_induction (D : Drawing W s) (J : Finset W.chordLabels → Prop) (empty : J ∅)
    (step : ∀ (a : Finset W.chordLabels) (k : W.chordLabels),
      (∀ j, j∈a ↔ chordVisit D j false<chordVisit D k false) → J a → J (insert k a)) : J Finset.univ := by
  classical
  have inj : Function.Injective (fun j : W.chordLabels => chordVisit D j false) := by
    intro i j eq
    apply Subtype.ext
    exact congrArg (fun z : W.ActiveLabel => z.val) (D.labels.injective (congrArg Prod.fst (D.shadow.distinct eq)))
  have inductionStep (a : Finset W.chordLabels)
      (initial : ∀ j∈a, ∀ i, chordVisit D i false<chordVisit D j false → i∈a) :
      J a := by
    induction a using Finset.strongInductionOn with
    | _ a ih =>
      rcases a.eq_empty_or_nonempty with h|ne
      · rw [h]; exact empty
      obtain ⟨k,hk,mx⟩ := a.exists_max_image (fun j => chordVisit D j false) ne
      let past := a.erase k
      have spec (j) : j∈past ↔ chordVisit D j false<chordVisit D k false := by
        constructor
        · intro h
          obtain ⟨jk,ja⟩ := Finset.mem_erase.mp h
          exact lt_of_le_of_ne (mx j ja) (inj.ne jk)
        · intro h; exact Finset.mem_erase.mpr ⟨fun eq => (eq ▸ h).false,initial k hk j h⟩
      have old := ih past (Finset.erase_ssubset hk) (fun j hj i lt => (spec i).mpr (lt.trans ((spec j).mp hj)))
      rw [←Finset.insert_erase hk]
      exact step past k spec old
  exact inductionStep Finset.univ (by simp)


theorem align_by_leaves (empty : Nonempty (C.Partial ∅))
    (step : ∀ (a : Finset W.chordLabels) (k : W.chordLabels),
      (∀ j, j∈a ↔ chordVisit D j false<chordVisit D k false) →
      C.Partial a → Nonempty (C.Partial (insert k a))) : Nonempty (C.Partial Finset.univ) :=
  initial_induction D (fun a => Nonempty (C.Partial a)) empty
    (fun a k h box => step a k h box.some)

end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
