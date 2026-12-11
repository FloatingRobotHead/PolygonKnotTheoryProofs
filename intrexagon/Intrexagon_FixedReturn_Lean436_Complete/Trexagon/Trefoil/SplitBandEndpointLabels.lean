import TrexagonCompat
import Trefoil.PhysicalRailClosure
import Trefoil.LocalSmoothingReplacement

namespace Trefoil.Tangle
open Set Metric Topology
noncomputable section

private theorem choose_closed_side {P X Y : Set Space} (pc : IsPreconnected P)
    (xc : IsClosed X) (yc : IsClosed Y) (apart : Disjoint X Y) (cover : P⊆X∪Y) :
    P⊆X ∨ P⊆Y := by
  by_cases first : P⊆X
  · exact .inl first
  right
  obtain ⟨x,hx,xn⟩ := not_subset.mp first
  intro y hy
  by_contra yn
  obtain ⟨w,_,wx,wy⟩ := isPreconnected_closed_iff.mp pc X Y xc yc cover
    ⟨y,hy,(cover hy).resolve_right yn⟩ ⟨x,hx,(cover hx).resolve_left xn⟩
  exact disjoint_left.mp apart wx wy

private theorem ends_must_meet_both {B : Time × Time → Space} (cb : Continuous B)
    {S X Y : Set Space} (sc : IsPreconnected S) (corner : B (0,0)∈S)
    (surgery : bandSmoothing B S=X∪Y) (xc : IsClosed X) (yc : IsClosed Y)
    (apart : Disjoint X Y) (yn : Y.Nonempty) :
    ¬(∀ z u : Time, z=0 ∨ z=1 → B (z,u)∈X) := by
  intro ends
  have untouched : Disjoint Y (range B) := by
    apply disjoint_left.mpr
    rintro x hy inB
    have sm : x∈bandSmoothing B S := surgery ▸ Or.inr hy
    rcases sm with p|⟨⟨z,u⟩,h,rfl⟩
    · exact p.2 inB
    · exact disjoint_left.mp apart (ends z u h) hy
  have partition : S⊆(X∪range B)∪Y := by
    intro x hx
    by_cases inB : x∈range B
    · exact .inl (.inr inB)
    have sm : x∈bandSmoothing B S := .inl ⟨hx,inB⟩
    rw [surgery] at sm
    exact sm.elim (fun h => .inl (.inl h)) (.inr ·)
  have disj : Disjoint (X∪range B) Y := disjoint_union_left.mpr ⟨apart,untouched.symm⟩
  rcases choose_closed_side sc (xc.union (isCompact_range cb).isClosed) yc disj partition with h|h
  · obtain ⟨y,hy⟩ := yn
    have sm : y∈bandSmoothing B S := surgery ▸ Or.inr hy
    have ys : y∈S := sm.elim (fun p => p.1) (fun ⟨p,_,eq⟩ =>
      (disjoint_left.mp untouched hy ⟨p,eq⟩).elim)
    exact disjoint_left.mp disj (h ys) hy
  · exact disjoint_left.mp untouched (h corner) (mem_range_self _)

theorem split_surgery_tip_labels {B : Time × Time → Space} (cb : Continuous B)
    {S X Y : Set Space} (sc : IsPreconnected S) (corner : B (0,0)∈S)
    (surgery : bandSmoothing B S=X∪Y) (xc : IsClosed X) (yc : IsClosed Y)
    (apart : Disjoint X Y) (xn : X.Nonempty) (yn : Y.Nonempty) :
    (B (0,0)∈X ∧ B (1,0)∈Y) ∨ (B (0,0)∈Y ∧ B (1,0)∈X) := by
  have face (z : Time) (hz : z=0 ∨ z=1) :
      (∀ u : Time, B (z,u)∈X) ∨ (∀ u : Time, B (z,u)∈Y) := by
    let f (u : Time) := B (z,u)
    have cf : Continuous f := cb.comp (continuous_const.prodMk continuous_id)
    have cover : range f⊆X∪Y := by
      rintro _ ⟨u,rfl⟩
      rw [←surgery]
      exact .inr ⟨(z,u),hz,rfl⟩
    exact (choose_closed_side (isPreconnected_range cf) xc yc apart cover).imp
      (fun s u => s (mem_range_self u)) (fun s u => s (mem_range_self u))
  rcases face 0 (.inl rfl) with left|left <;> rcases face 1 (.inr rfl) with right|right
  · exact (ends_must_meet_both cb sc corner surgery xc yc apart yn (by
      rintro z u (rfl|rfl)
      · exact left u
      · exact right u)).elim
  · exact .inl ⟨left 0,right 0⟩
  · exact .inr ⟨left 0,right 0⟩
  · exact (ends_must_meet_both cb sc corner (surgery.trans (union_comm _ _)) yc xc apart.symm xn (by
      rintro z u (rfl|rfl)
      · exact left u
      · exact right u)).elim

theorem unknot_preconnected {S : Set Space} (h : IsUnknot S) : IsPreconnected S := by
  obtain ⟨F,_,_,_,last⟩ := h
  let H := F 1
  have img : H '' S=roundCircle := last
  have cs : IsPreconnected roundCircle := by
    apply isPreconnected_range
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Function.comp_def] <;> fun_prop
  have back : H.symm '' roundCircle=S := by
    rw [←img,image_image]
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using! (image_id S)
  rw [←back]
  exact cs.image _ H.symm.continuous.continuousOn

end
end Trefoil.Tangle
