import SmoothDeletionDiagram
import FiniteBatch
namespace KnotRemanence.Oriented.Progress
open Set Topology PolygonRounding
open scoped ContDiff
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Pointwise oriented identification, with a smooth increasing clock onto the
punctured parameter circle. -/
def SmoothClosesTo (f : ℝ → PullSpace) (K : Curve) : Prop :=
  ∃ (c : ℝ) (H : AmbientIsotopy (OnePoint PullSpace)),
    H.homeomorph 1 (K (c : AddCircle (1:ℝ)) : OnePoint PullSpace) = OnePoint.infty ∧
    ∀ t : ℝ, H.homeomorph 1 (K ((c+smoothClock t : ℝ) : AddCircle (1:ℝ)) : OnePoint PullSpace) =
      (f t : OnePoint PullSpace)

/-- Compatibility with the original piecewise-clock certificate. The change
of long parameter is an increasing homeomorphism, identical on both tails. -/
theorem SmoothClosesTo.original_clock {f : ℝ → PullSpace} {K : Curve} (h : SmoothClosesTo f K) :
    ∃ e : ℝ ≃o ℝ, (∀ t, 5 ≤ |t| → e t = t) ∧ ClosesTo (f ∘ e) K := by
  obtain ⟨c,H,origin,finite⟩ := h
  let R : ℝ := 5
  have hR : 2 < R := by norm_num [R]
  let q : ℝ ≃o ℝ := (toOld_strict hR).orderIsoOfSurjective _ (toOld_bijective hR).surjective
  have clock (t : ℝ) : longCutClock R (q t) = smoothClock t := clock_toOld hR t
  refine ⟨q.symm,?_,c,R,hR,H,origin,?_⟩
  · intro t ht
    apply q.injective
    rw [q.apply_symm_apply]
    apply (longCutClock_strictMono hR).injective
    rw [clock]
    rcases le_abs.mp ht with h|h
    · exact (longCutClock_right hR h).trans (smoothClock_right h).symm
    · exact (longCutClock_left hR (by dsimp [R]; linarith)).trans (smoothClock_left (by linarith)).symm
  · intro t
    have eq := clock (q.symm t)
    rw [q.apply_symm_apply] at eq
    rw [eq]
    exact finite _

-- This numbering lemma is reproduced from the parent proof's private
-- polygon_clock_numbering in OrientedPolygonFormula.lean.
private theorem numbering_clock {I : Type*} [Fintype I] [TopologicalSpace I]
    [DiscreteTopology I] (P : CyclicPolygon I Point3) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ I) (hr : ∀ i, e (finRotate m i) = P.next (e i)) :
    polygon hm (P.point ∘ e) = closedSource 1 0 (P.periodicParam (e ⟨0,by omega⟩)) := by
  let hcard : Fintype.card I = m := (Fintype.card_congr e).symm.trans (Fintype.card_fin m)
  let e' := (finCongr hcard).trans e
  have rotate {v w : ℕ} (h : v = w) (i : Fin v) :
      finCongr h (finRotate v i) = finRotate w (finCongr h i) := by subst w; rfl
  have he (i) : e' (finRotate _ i) = P.next (e' i) := by
    change e (finCongr hcard (finRotate _ i)) = _
    rw [rotate,hr]
    rfl
  let a := e ⟨0,by omega⟩
  have orbit : P.orbitEnumeration a = e' := P.orbitEnumeration_of_rotation e' he
  let Q := numberedPolygon hm (P.point ∘ e)
  let z : Fin m := ⟨0,by omega⟩
  rw [EndpointAudit.polygon_eq_periodic]
  funext x
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have ht : t ∈ Ico 0 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property
  change Q.periodicParam z t = P.periodicParam a t
  obtain ⟨i,s,_,eqt⟩ := Q.exists_edgeTime z ht
  have sameTime : Q.edgeTime z i s = P.edgeTime a (e i) s := by
    rw [CyclicPolygon.edgeTime,CyclicPolygon.edgeTime,orbit,EndpointAudit.numbered_clock_index hm]
    simp [e',hcard]
  rw [eqt,Q.periodicParam_edge,sameTime,P.periodicParam_edge]
  change AffineMap.lineMap _ (P.point (e (finRotate m i))) _ = _
  rw [hr]; rfl

private theorem numbering_shift {I : Type*} [Fintype I] [TopologicalSpace I]
    [DiscreteTopology I] (P : CyclicPolygon I Point3) (a : I) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ I) (hr : ∀ i, e (finRotate m i) = P.next (e i)) :
    ∃ δ : ℝ, ∀ t : ℝ, P.periodicParam a t = polygon hm (P.point ∘ e) ((δ+t : ℝ) : AddCircle (1:ℝ)) := by
  rw [numbering_clock P hm e hr]
  obtain ⟨δ,h⟩ := periodic_rebase P a (e ⟨0,by omega⟩)
  exact ⟨δ,fun t => (h t).trans (closedSource_periodic_coe _ (P.periodicParam_periodic _) _).symm⟩

private theorem deletion_numbering (T : DeletionTest) (a : T.D.Retained T.x) :
    let Q := (numberedPolygon (by have := T.hn; omega) (T.p T.t)).delete T.D T.rotation (by simpa using T.hn) T.x
    ∃ δ : ℝ, ∀ t : ℝ, Q.periodicParam a t = T.curve ((δ+t : ℝ) : AddCircle (1:ℝ)) := by
  intro Q
  unfold DeletionTest.curve deletionCurve
  split
  · rename_i hx
    let e : Fin T.n ≃ T.D.Retained T.x :=
      ⟨fun i => ⟨i,by rw [hx]; exact T.D.removed_zero i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    apply numbering_shift Q a (by have := T.hn; omega : 3 ≤ T.n) e
    intro i
    apply Subtype.ext
    change finRotate T.n i = T.D.nextIndex T.x (e i).val
    simp [e,hx,IndependentDeletion.nextIndex,T.D.removed_zero,T.rotation]
  · exact numbering_shift Q a _ (T.D.retainedIndexOrder T.x) (T.D.retainedIndexOrder_next T.hn T.rotation T.x)

structure RoundedRepresentative (T : DeletionTest) where
  f : ℝ → PullSpace
  smooth : ContDiff ℝ ∞ f
  regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0
  diagram : RealizesLongDiagram f T.diagram
  closure : SmoothClosesTo f T.curve

theorem rounded_representative (T : DeletionTest) : Nonempty (RoundedRepresentative T) := by
  obtain ⟨a,cut,⟨M⟩⟩ := smooth_deletion_diagram T.D T.hn T.rotation T.p T.continuous T.N T.j T.nonzero
    T.t T.general T.regular T.x T.diagram T.represents
  obtain ⟨δ,shift⟩ := deletion_numbering T a
  obtain ⟨H,origin,finite⟩ := M.orientedClosure
  refine ⟨⟨M.f,M.smooth,M.regular,M.diagram,δ+cut.cut,H,?_,?_⟩⟩
  · rw [← shift]; exact origin
  · intro t
    rw [add_assoc,← shift]
    exact finite t

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

/-- The public analytic statement using the constructed models. Its remaining
inputs are closure evaluation and a common fit for each finite batch. -/
theorem manuscript_with_rounded_deletions {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (input : 1 ≤ d → Invariant v → HasOrder (system d) v →
      ∃ value : (ℝ → PullSpace) → G,
        (∀ T (M : RoundedRepresentative T), value M.f = extended (fun K => v K - v unknot) T.curve) ∧
        ∀ (batch : Finset DeletionTest) (models : ∀ T ∈ batch, RoundedRepresentative T),
          ∃ w : ArrowShape → G, ∀ T (h : T ∈ batch), value (models T h).f = shapeValue w d T.diagram) :
    Manuscript4d d v := by
  apply manuscript_of_finite_batches
  intro hd hv ft batch
  obtain ⟨value,close,fit⟩ := input hd hv ft
  let models := fun (T : DeletionTest) (_ : T ∈ batch) => Classical.choice (rounded_representative T)
  obtain ⟨w,hw⟩ := fit batch models
  exact ⟨w,fun T ht => (close T (models T ht)).symm.trans (hw T ht)⟩

#print axioms SmoothClosesTo.original_clock
#print axioms rounded_representative
#print axioms manuscript_with_rounded_deletions
end
end KnotRemanence.Oriented.Progress
