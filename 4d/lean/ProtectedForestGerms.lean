import PartialTreeAlignment
import CompactChartMotion
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Partial
open Set Filter Topology GPVPositionedWord CompactChartMotion
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool} {D : Drawing W s} {F : Drawing V t}
  {r : W.chordLabels ≃ V.chordLabels} {C : TreeClock D F r} {a : Finset W.chordLabels}

/-- A planar motion whose compact support misses the protected forest preserves
any already matched parameter germ based on that forest. -/
theorem preserve_shadow_germ (P : C.Partial a) (M : AmbientIsotopy ProjectionPlane)
    {S : Set ProjectionPlane} (closed : IsClosed S) (supp : Supported M S)
    (dis : Disjoint S (F.forest (a.image r))) {x : ℝ}
    (forest : F.shadow.curve (C.f x) ∈ F.forest (a.image r))
    (germ : ∀ᶠ u in 𝓝 x, P.H.homeomorph 1 (D.shadow.curve u) = F.shadow.curve (C.f u)) :
    ∀ᶠ u in 𝓝 x, (P.H.trans M).homeomorph 1 (D.shadow.curve u) = F.shadow.curve (C.f u) := by
  have miss : F.shadow.curve (C.f x) ∉ S := fun h => Set.disjoint_left.mp dis h forest
  have near := (F.shadow.smooth.continuous.comp C.f.continuous).continuousAt
    (x:=x) (closed.isOpen_compl.mem_nhds miss)
  filter_upwards [germ,near] with u eq avoid
  exact (congrArg (M.homeomorph 1) eq).trans (supp 1 _ avoid)

/-- Composition with a supported leaf motion preserves the seam from both
sides and both branch germs of every previously aligned marked crossing. -/
theorem preserve_arms (P : C.Partial a) (M : AmbientIsotopy ProjectionPlane) {S : Set ProjectionPlane}
    (compact : IsCompact S) (supp : Supported M S) (dis : Disjoint S (F.forest (a.image r)))
    (intF : ∀ q, 0<F.shadow.visit q)
    (g0 : ∀ᶠ u in 𝓝 (0:ℝ), P.H.homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u))
    (g1 : ∀ᶠ u in 𝓝 (1:ℝ), P.H.homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u))
    (marks : ∀ j∈a, ∀ b, ∀ᶠ u in 𝓝 (chordVisit D j b), P.H.homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u)) :
    (∀ᶠ u in 𝓝 (0:ℝ), (P.H.trans M).homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u)) ∧
    (∀ᶠ u in 𝓝 (1:ℝ), (P.H.trans M).homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u)) ∧
    ∀ j∈a, ∀ b, ∀ᶠ u in 𝓝 (chordVisit D j b), (P.H.trans M).homeomorph 1 (D.shadow.curve u)=F.shadow.curve (C.f u) := by
  have root : F.shadow.curve 0 ∈ F.forest (a.image r) := Or.inl rfl
  refine ⟨P.preserve_shadow_germ M compact.isClosed supp dis (by simpa only [C.zero] using root) g0,
    P.preserve_shadow_germ M compact.isClosed supp dis ?_ g1,fun j hj b => P.preserve_shadow_germ M compact.isClosed supp dis ?_ (marks j hj b)⟩
  · rw [C.one,show F.shadow.curve 1 = F.shadow.curve 0 by simpa using F.shadow.periodic 0]; exact root
  · rw [C.visit]
    have h : F.shadow.curve (chordVisit F (r j) b)=F.shadow.curve (chordVisit F (r j) false) := by
      cases b
      · rfl
      · exact (F.shadow.pair _).symm
    rw [h];exact Or.inr (mem_iUnion.mpr ⟨r j,mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hj,_,
      ⟨(F.prev_lt (intF _)).le,le_rfl⟩,rfl⟩⟩)
#print axioms preserve_arms
end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Partial
