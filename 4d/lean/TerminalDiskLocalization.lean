import TerminalIntervalLocalization
import TreeExteriorSeparation
import ExteriorClosedCurves
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Set Filter Topology GPVPositionedWord MarkedPlane Progress.ExteriorLayers
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool}
variable {D : Drawing W s} {F : Drawing V t} {r : W.chordLabels ≃ V.chordLabels}
variable {C : TreeClock D F r}

abbrev Partial.p (P : C.Partial Finset.univ) (x : ℝ) := P.H.homeomorph 1 (D.shadow.curve x)
abbrev Partial.q (_P : C.Partial Finset.univ) (x : ℝ) := F.shadow.curve (C.f x)

/-- The marked branch correspondence holds on collars, including the two
sides of the seam. These are pointwise comparisons of the actual shadows. -/
def Partial.Germs (P : C.Partial Finset.univ) : Prop :=
  (∀ᶠ x in 𝓝 (0:ℝ), P.p x=P.q x) ∧ (∀ᶠ x in 𝓝 (1:ℝ), P.p x=P.q x) ∧
    ∀ k b, ∀ᶠ x in 𝓝 (chordVisit D k b), P.p x=P.q x

namespace Partial
variable (P : C.Partial Finset.univ)

private def agree := interior {x : ℝ | P.p x=P.q x}

private theorem core_agrees (g : P.Germs) (k : W.chordLabels) : D.incoming k ⊆ P.agree := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  rcases hx.1.eq_or_lt with lo|lo
  · rw [←lo]
    rcases D.prev_cases (chordVisit D k false) with eq|⟨j,b,eq,_⟩
    · rw [eq]; exact g.1
    · rw [←eq]; exact g.2.2 j b
  · rcases hx.2.eq_or_lt with hi|hi
    · rw [hi]; exact g.2.2 k false
    · filter_upwards [Ioo_mem_nhds lo hi] with y hy
      exact P.edges k (Finset.mem_univ k) y (Ioo_subset_Icc_self hy)

private theorem ends_agree (g : P.Germs) (j) : D.prev (D.exitTime j)∈P.agree ∧ D.exitTime j∈P.agree := by
  constructor <;> apply mem_interior_iff_mem_nhds.mpr
  · rcases D.prev_cases (D.exitTime j) with eq|⟨k,b,eq,_⟩
    · rw [eq]; exact g.1
    · rw [←eq]; exact g.2.2 k b
  · cases j
    · exact g.2.1
    · exact g.2.2 _ true

theorem entire_forest : P.H.homeomorph 1 '' D.forest Finset.univ = F.forest Finset.univ := by
  have full : Finset.univ.image r = Finset.univ := Finset.image_univ_of_surjective r.surjective
  rw [P.image_forest,full]

/-- An open neighborhood of the ENTIRE aligned tree missing every point of
both drawings at every parameter at which their projections differ. -/
theorem common_difference_neighborhood (od : W.Ordered) (ov : V.Ordered) (td : W.Terminal) (tv : V.Terminal)
    (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q) (g : P.Germs) :
    ∃ U : Set ProjectionPlane, IsOpen U ∧ F.forest Finset.univ ⊆ U ∧
      ∀ x∈Icc (0:ℝ) 1, P.p x≠P.q x → P.p x∉U ∧ P.q x∉U := by
  obtain ⟨K,inK,_,stat⟩ := D.localize_connectors od P.agree isOpen_interior (P.core_agrees g) (P.ends_agree g) ∅
  let pPieces := ⋃ j, P.p '' Icc (K.left j) (K.right j)
  let qPieces := ⋃ j, P.q '' Icc (K.left j) (K.right j)
  have hp : Continuous P.p := (P.H.homeomorph 1).continuous.comp D.shadow.smooth.continuous
  have hq : Continuous P.q := F.shadow.smooth.continuous.comp C.f.continuous
  have closed : IsClosed (pPieces∪qPieces) := ((isCompact_iUnion (fun j => isCompact_Icc.image hp) :
    IsCompact pPieces).union (isCompact_iUnion fun j => isCompact_Icc.image hq)).isClosed
  refine ⟨(pPieces ∪ qPieces)ᶜ,closed.isOpen_compl,?_,?_⟩
  · intro z hz bad
    rcases bad with h|h
    · obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp h
      rw [←P.entire_forest] at hz
      obtain ⟨v,hv,eq⟩ := hz
      exact D.exit_avoids_forest od td intD _ (inK j hu) ((P.H.homeomorph 1).injective eq ▸ hv)
    · obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp h
      exact F.exit_avoids_forest ov tv intF _ ((C.exitGap_iff j _).mp (inK j hu)) hz
  · intro x hx ne
    have active : ∃ j, x∈Ioo (K.left j) (K.right j) := by
      by_contra! empty
      exact ne (interior_subset (stat x hx empty))
    obtain ⟨j,hj⟩ := active
    exact ⟨fun off => off (Or.inl (mem_iUnion.mpr ⟨j,x,Ioo_subset_Icc_self hj,rfl⟩)),
      fun off => off (Or.inr (mem_iUnion.mpr ⟨j,x,Ioo_subset_Icc_self hj,rfl⟩))⟩

/-- A separated disk and an unused boundary pole give the complete disk
placement required by the comparison of closed resolution corners. Arbitrary
returns through the disk along already identical collars are allowed. -/
theorem disk_period (od : W.Ordered) (ov : V.Ordered) (td : W.Terminal) (tv : V.Terminal)
    (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q) (g : P.Germs)
    {a : ℝ} (chart : ProjectionPlane ≃ₜ ProjectionPlane)
    (tree : ∀ z∈F.forest Finset.univ, diskPower a (chart z)<0)
    (clear : ∀ x∈Icc (0:ℝ) 1, P.p x≠P.q x → 0<diskPower a (chart (P.p x)) ∧ 0<diskPower a (chart (P.q x)))
    (pole : ∀ x∈Icc (0:ℝ) 1, 0<normSquare (chart (P.p x)) ∧ 0<normSquare (chart (P.q x))) :
    ∃ K : DescendingOutsideIntervals (Option W.chordLabels),
      (∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) ∧
      (∀ i : W.ActiveLabel, i.val∈W.arrows → ∀ b, ∃ j, D.shadow.visit (D.labels i,b)∈Ioo (K.left j) (K.right j)) ∧
      (∀ i : V.ActiveLabel, i.val∈V.arrows → ∀ b, ∃ j, C.f.symm (F.shadow.visit (F.labels i,b))∈Ioo (K.left j) (K.right j)) ∧
      DiskPeriod K a chart P.p P.q := by
  let pDisc := {x : ℝ | diskPower a (chart (P.p x))<0}
  let G := P.agree ∩ pDisc
  have powC : Continuous (diskPower a) := by unfold diskPower; fun_prop
  have op : IsOpen G := isOpen_interior.inter (isOpen_lt (powC.comp (chart.continuous.comp
    ((P.H.homeomorph 1).continuous.comp D.shadow.smooth.continuous))) continuous_const)
  have tr {x : ℝ} (hx : D.shadow.curve x ∈ D.forest Finset.univ) : x∈pDisc :=
    tree (P.p x) (P.entire_forest ▸ (mem_image_of_mem (P.H.homeomorph 1) hx))
  have core (k) (x) (hx : x∈D.incoming k) : x∈G :=
    ⟨P.core_agrees g k hx,tr (Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_univ k,x,hx,rfl⟩⟩))⟩
  have endG (j) : D.prev (D.exitTime j)∈G ∧ D.exitTime j∈G := by
    have q := P.ends_agree g j
    have h := D.gap_ends_on_forest intD j
    exact ⟨⟨q.1,tr h.1⟩,⟨q.2,tr h.2⟩⟩
  let ds := Finset.univ.image D.shadow.visit
  let fs := Finset.univ.image (fun q => C.f.symm (F.shadow.visit q))
  obtain ⟨K,sub,retain,stay⟩ := D.localize_connectors od G op (fun k x hx => core k x hx) endG (ds∪fs)
  refine ⟨K,sub,?_,?_,?_,?_,?_,pole⟩
  · intro i arr v
    obtain ⟨j,h,_⟩ := D.ordinary_exitGap od td intD i arr v
    exact ⟨j,retain j _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) h⟩
  · intro i arr v
    obtain ⟨j,h,_⟩ := F.ordinary_exitGap ov tv intF i arr v
    let j' := j.map r.symm
    have eq : j'.map r=j := by cases j <;> simp [j']
    refine ⟨j',retain j' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) ((C.exitGap_iff j' _).mpr ?_)⟩
    rwa [C.f.apply_symm_apply,eq]
  · intro j
    have l := (sub j (left_mem_Icc.mpr (K.nondegenerate j).le)).1
    have rr := (sub j (right_mem_Icc.mpr (K.nondegenerate j).le)).2
    exact ⟨(D.prev_nonneg _).trans l.le,rr.le.trans (by cases j; rfl; exact (D.shadow.inPeriod _).2.le)⟩
  · intro x hx out
    have z := stay x hx out
    exact ⟨interior_subset z.1,z.2.le⟩
  · intro j x hx
    by_cases eq : P.p x=P.q x
    · exact Or.inl eq
    have h := sub j (Ioo_subset_Icc_self hx)
    exact Or.inr (clear x ⟨(D.prev_nonneg _).trans h.1.le,h.2.le.trans
      (by cases j; rfl; exact (D.shadow.inPeriod _).2.le)⟩ eq)

end Partial
end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
