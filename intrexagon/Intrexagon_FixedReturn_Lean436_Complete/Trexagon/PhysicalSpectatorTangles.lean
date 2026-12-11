import TrexagonCompat
import Trefoil.Statement

namespace Trefoil.SpectatorEdit
open Set Metric Topology
noncomputable section

structure Edits (ι : Type*) [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι] where
  center : ι → Space
  radius : ι → ℝ
  positive : ∀ j, 0 < radius j
  apart : Pairwise (fun j k => Disjoint (closedBall (center j) (radius j))
    (closedBall (center k) (radius k)))
  old : ι × Bool × Time → Space
  newPath : ι × Bool × Time → Space
  oldEmb : IsEmbedding old
  newEmb : IsEmbedding newPath
  endpoints : ∀ j e (u : Time), u = 0 ∨ u = 1 → newPath (j,e,u) = old (j,e,u)
  boundary : ∀ j e (u : Time), u = 0 ∨ u = 1 → old (j,e,u) ∈ sphere (center j) (radius j)
  interior : ∀ j e (u : Time), u ≠ 0 → u ≠ 1 →
    old (j,e,u) ∈ ball (center j) (radius j) ∧ newPath (j,e,u) ∈ ball (center j) (radius j)

namespace Edits
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι] (P : Edits ι)
def rooms := ⋃ j, ball (P.center j) (P.radius j)
def carrier := P.roomsᶜ ∪ range P.old

noncomputable def replace (x : Space) : Space := by
  classical
  exact if hx : x ∈ range P.old then P.newPath (P.oldEmb.toHomeomorph.symm ⟨x,hx⟩) else x

theorem on_old (d) : P.replace (P.old d) = P.newPath d := by
  classical
  have h : (⟨P.old d,mem_range_self d⟩ : range P.old) = P.oldEmb.toHomeomorph d := rfl
  simp [replace, h]

theorem fixed {x} (hx : x ∉ P.rooms) : P.replace x = x := by
  classical
  by_cases h : x ∈ range P.old
  · obtain ⟨⟨j,e,u⟩,rfl⟩ := h
    rw [on_old]
    apply P.endpoints
    by_contra! ends
    exact hx (mem_iUnion.mpr ⟨j,(P.interior j e u ends.1 ends.2).1⟩)
  · simp [replace,h]

theorem fixed_at_endpoint (j e) (u : Time) (h : u = 0 ∨ u = 1) :
    P.replace (P.old (j,e,u)) = P.old (j,e,u) := (P.on_old _).trans (P.endpoints j e u h)

private theorem local_action (x : Space) : P.replace x = x ∨
    ∃ j, x ∈ ball (P.center j) (P.radius j) ∧ P.replace x ∈ ball (P.center j) (P.radius j) := by
  classical
  by_cases h : x ∈ range P.old
  · obtain ⟨⟨j,e,u⟩,rfl⟩ := h
    by_cases ends : u=0 ∨ u=1
    · exact Or.inl (P.fixed_at_endpoint _ _ _ ends)
    · push_neg at ends
      exact Or.inr ⟨j,(P.interior j e u ends.1 ends.2).1,
        P.on_old _ ▸ (P.interior j e u ends.1 ends.2).2⟩
  · exact Or.inl (by simp [replace,h])

theorem stays {x} (hx : x ∈ P.rooms) : P.replace x ∈ P.rooms := by
  rcases P.local_action x with eq|⟨j,_,inside⟩
  · rwa [eq]
  · exact mem_iUnion.mpr ⟨j,inside⟩

theorem continuousOn_carrier : ContinuousOn P.replace P.carrier := by
  have closedOld : IsClosed (range P.old) := (isCompact_range P.oldEmb.continuous).isClosed
  apply ContinuousOn.union_of_isClosed (hs := (isOpen_iUnion (fun _ => isOpen_ball)).isClosed_compl) (ht := closedOld)
  · exact continuous_id.continuousOn.congr (fun x hx => P.fixed hx)
  · apply continuousOn_iff_continuous_restrict.mpr
    have eq : (range P.old).domRestrict P.replace = P.newPath ∘ P.oldEmb.toHomeomorph.symm := by
      funext x
      obtain ⟨x,⟨d,rfl⟩⟩ := x
      change P.replace (P.old d) = _
      rw [P.on_old]
      have h : (⟨P.old d,mem_range_self d⟩ : range P.old) = P.oldEmb.toHomeomorph d := rfl
      simp [Function.comp_def,h]
    rw [eq]
    exact P.newEmb.continuous.comp P.oldEmb.toHomeomorph.symm.continuous

theorem injOn_carrier : InjOn P.replace P.carrier := by
  intro x hx y hy eq
  by_cases xi : x ∈ P.rooms
  · have yi : y ∈ P.rooms := by
      by_contra yn
      exact yn (P.fixed yn ▸ eq ▸ P.stays xi)
    obtain ⟨d,rfl⟩ := hx.resolve_left (fun h => h xi)
    obtain ⟨f,rfl⟩ := hy.resolve_left (fun h => h yi)
    rw [P.on_old,P.on_old] at eq
    exact congrArg _ (P.newEmb.injective eq)
  · have yn : y ∉ P.rooms := by
      intro yi
      exact xi (P.fixed xi ▸ eq.symm ▸ P.stays yi)
    rwa [P.fixed xi,P.fixed yn] at eq

theorem embeds {A : Type*} [TopologicalSpace A] [CompactSpace A] {f : A → Space}
    (hf : IsEmbedding f) (covered : ∀ d, f d ∈ P.carrier) : IsEmbedding (P.replace ∘ f) := by
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · exact P.continuousOn_carrier.comp_continuous hf.continuous covered
  · exact fun x y eq => hf.injective (P.injOn_carrier (covered x) (covered y) eq)

def editedKnot (T : Set Space) := (T \ P.rooms) ∪ range P.newPath

theorem image_eq_edited {T : Set Space} (oldIn : range P.old ⊆ T)
    (covered : T ∩ P.rooms ⊆ range P.old) : P.replace '' T = P.editedKnot T := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases inside : y ∈ P.rooms
    · obtain ⟨d,rfl⟩ := covered ⟨hy,inside⟩
      exact Or.inr ⟨d,(P.on_old d).symm⟩
    · rw [P.fixed inside]
      exact Or.inl ⟨hy,inside⟩
  · rintro (⟨hT,hU⟩|⟨d,rfl⟩)
    · exact ⟨x,hT,P.fixed hU⟩
    · exact ⟨_,oldIn (mem_range_self d),P.on_old d⟩

theorem maps_side {S : Set Space}
    (side : ∀ j, ball (P.center j) (P.radius j) ⊆ S ∨ Disjoint (ball (P.center j) (P.radius j)) S) :
    MapsTo P.replace S S := by
  intro x hx
  rcases P.local_action x with eq|⟨j,old,new⟩
  · rwa [eq]
  · exact (side j).elim (fun h => h new) (fun h => (disjoint_left.mp h old hx).elim)

end Edits
end
end Trefoil.SpectatorEdit
