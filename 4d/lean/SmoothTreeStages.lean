import SmoothSeam
import LeafTipDeterminant
import PartialTreeAlignment
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Set Filter Metric Topology GPVPositionedWord MarkedPlane CompactChartMotion
open scoped ContDiff
noncomputable section
variable {W V : GPVPositionedWord} {sg tg : ℕ→Bool} {D : Drawing W sg} {E : Drawing V tg}
    {r : W.chordLabels ≃ V.chordLabels}
variable (C : TreeClock D E r)

structure Stage (s : Finset W.chordLabels) extends C.Partial s where
  smooth : SmoothEnd H
  positive : PositiveEnd H
  atZero : ∀ᶠ x in 𝓝 (0:ℝ), H.homeomorph 1 (D.shadow.curve x)=E.shadow.curve (C.f x)
  atOne : ∀ᶠ x in 𝓝 (1:ℝ), H.homeomorph 1 (D.shadow.curve x)=E.shadow.curve (C.f x)
  branches : ∀ k ∈ s, ∀ b, ∀ᶠ x in 𝓝 (chordVisit D k b), H.homeomorph 1 (D.shadow.curve x)=E.shadow.curve (C.f x)

theorem empty_stage (zero : ∀ᶠ x in 𝓝 (0:ℝ), C.f x = x) (one : ∀ᶠ x in 𝓝 (1:ℝ), C.f x = x) :
    Nonempty (C.Stage ∅) := by
  obtain ⟨H,sm,pos,seam⟩ := C.seam_motion zero
  have origin := seam.self_of_nhds
  rw [C.zero] at origin
  refine ⟨⟨⟨H,origin,by simp⟩,sm,pos,seam,?_,by simp⟩⟩
  have tend : Tendsto (fun x : ℝ => x-1) (𝓝 1) (𝓝 0) := by
    simpa only [sub_self] using ((show Continuous (fun x : ℝ => x-1) by fun_prop).continuousAt (x := 1)).tendsto
  filter_upwards [tend.eventually seam,tend.eventually zero,one] with x hx h0 h1
  rw [h0] at hx; rw [h1]
  have rd : D.shadow.curve x = D.shadow.curve (x-1) := by simpa using D.shadow.periodic (x-1)
  have re : E.shadow.curve x = E.shadow.curve (x-1) := by simpa using E.shadow.periodic (x-1)
  exact (congrArg (H.homeomorph 1) rd).trans (hx.trans re.symm)

private theorem regular_after_plane (H : AmbientIsotopy ProjectionPlane) (smooth : SmoothEnd H)
    (f : ℝ → ProjectionPlane) (fs : ContDiff ℝ ∞ f) (reg : ∀ x, deriv f x ≠ 0) (x : ℝ) :
    deriv (fun t => H.homeomorph 1 (f t)) x ≠ 0 := by
  let g := fun t => H.homeomorph 1 (f t)
  have gs : ContDiff ℝ ∞ g := smooth.1.comp fs
  intro hz
  have d := ((smooth.2.differentiable (by simp) (g x)).hasFDerivAt).comp_hasDerivAt x
    ((gs.differentiable (by simp) x).hasDerivAt)
  change deriv g x=0 at hz
  rw [hz,map_zero] at d
  have ginv : ((H.homeomorph 1).symm ∘ g : ℝ → ProjectionPlane) = f := funext fun t => (H.homeomorph 1).symm_apply_apply _
  change HasDerivAt ((H.homeomorph 1).symm ∘ g) 0 x at d
  rw [ginv] at d
  exact reg x d.deriv

private theorem regular_after_clock (clock : ContDiff ℝ ∞ C.f) (speed : ∀ x, 0<deriv C.f x) (x : ℝ) :
    deriv (fun t => E.shadow.curve (C.f t)) x ≠ 0 := by
  have d := ((E.shadow.smooth.differentiable (by simp) (C.f x)).hasDerivAt).scomp x
    ((clock.differentiable (by simp) x).hasDerivAt)
  change deriv (E.shadow.curve ∘ C.f) x ≠ 0
  rw [d.deriv]
  exact smul_ne_zero (speed x).ne' (E.shadow.regular _)

/-- Attach the whole next leaf by a compactly supported smooth diffeomorphism
fixing all previously attached vertices in neighborhoods, and match the
complete incoming branch germ at its free endpoint. -/
theorem Stage.attach_incoming {s : Finset W.chordLabels} (P : C.Stage s)
    (ow : W.Ordered) (ov : V.Ordered) (tw : W.Terminal) (tv : V.Terminal)
    (intD : ∀ i, 0<D.shadow.visit i) (clock : ContDiff ℝ ∞ C.f) (speed : ∀ x, 0<deriv C.f x)
    (k : W.chordLabels) (spec : ∀ j, j∈s ↔ chordVisit D j false < chordVisit D k false) :
    ∃ (L : AmbientIsotopy ProjectionPlane) (S : Set ProjectionPlane), SmoothEnd L ∧ IsCompact S ∧
      Disjoint S (E.forest (s.image r)) ∧ Supported L S ∧
      (∀ x ∈ D.incoming k, L.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve x))=E.shadow.curve (C.f x)) ∧
      ∀ᶠ x in 𝓝 (chordVisit D k false),
        L.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve x))=E.shadow.curve (C.f x) := by
  let f := fun t => P.H.homeomorph 1 (D.shadow.curve t)
  let g := fun t => E.shadow.curve (C.f t)
  let b := chordVisit D k false
  let a := D.prev b
  have ab : a<b := D.prev_lt (intD _)
  have root : f =ᶠ[𝓝 a] g := by
    rcases D.next_attachment ow s k (fun j lt => (spec j).mpr lt) with h | ⟨j,hj,e,h⟩
    · change a=0 at h; rw [h]; exact P.atZero
    · change a=chordVisit D j e at h; rw [h]; exact P.branches j hj e
  obtain ⟨ε,ep,hε⟩ := Metric.mem_nhds_iff.mp root
  let c := a + min ε (b-a)/2
  have m : 0 < min ε (b-a) := lt_min ep (sub_pos.mpr ab)
  have ac : a<c := by dsimp [c]; linarith
  have cb : c≤b := by dsimp [c]; linarith [min_le_right ε (b-a)]
  have collar : EqOn f g (Icc a c) := by
    intro x hx
    apply hε
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have le : x ≤ a + min ε (b-a)/2 := hx.2
    linarith [min_le_left ε (b-a)]
  have fi : InjOn f (Icc a b) := fun x hx y hy eq => D.incoming_embeds ow tw k hx hy ((P.H.homeomorph 1).injective eq)
  have gi : InjOn g (Icc a b) := by
    intro x hx y hy eq
    apply C.f.injective
    exact E.incoming_embeds ov tv (r k) ((C.incoming_iff k x).mp hx) ((C.incoming_iff k y).mp hy) eq
  have clear {x} (hx : x∈Ioc a b) := P.toPartial.clear_next ow ov tw tv k (fun j h => (spec j).mp h) hx
  obtain ⟨L,S,sm,comp,apart,sup,edge,germ⟩ := align_leaf_with_tip _ _ (P.smooth.1.comp D.shadow.smooth)
    (E.shadow.smooth.comp clock) ab (fun x _ => regular_after_plane P.H P.smooth _ D.shadow.smooth D.shadow.regular x)
    (fun x _ => regular_after_clock C clock speed x) fi gi ac cb collar _ (E.forest_compact _).isClosed
    (fun x hx => (clear hx).1) (fun x hx => (clear hx).2)
  exact ⟨L,S,sm,comp,apart.mono Subset.rfl (subset_insert _ _),sup,edge,germ⟩

end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
#print axioms KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Stage.attach_incoming
