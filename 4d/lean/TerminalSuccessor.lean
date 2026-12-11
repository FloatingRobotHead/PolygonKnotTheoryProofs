import SmoothTreeStages
import FreeTipRepair
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Set Filter Topology GPVPositionedWord MarkedPlane CompactChartMotion
open scoped ContDiff
noncomputable section
variable {W V : GPVPositionedWord} {sg tg : ℕ→Bool} {D : Drawing W sg} {E : Drawing V tg}
    {r : W.chordLabels ≃ V.chordLabels} (C : TreeClock D E r)

/-- Attach a new first-visit edge and match both parametrized germs at its
tip by a smooth diffeomorphism supported away from the earlier forest. -/
theorem Stage.attach_edge_and_branches {s : Finset W.chordLabels} (P : C.Stage s)
    (ow : W.Ordered) (ov : V.Ordered) (tw : W.Terminal) (tv : V.Terminal)
    (intD : ∀ i, 0<D.shadow.visit i) (clock : ContDiff ℝ ∞ C.f) (speed : ∀ x, 0<deriv C.f x)
    (k : W.chordLabels) (spec : ∀ j, j∈s ↔ chordVisit D j false < chordVisit D k false)
    (sign : sg k.val=tg (r k).val) :
    ∃ (A : AmbientIsotopy ProjectionPlane) (S : Set ProjectionPlane), SmoothEnd A ∧ IsCompact S ∧
      Disjoint S (E.forest (s.image r)) ∧ Supported A S ∧
      (∀ x ∈ D.incoming k, A.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve x))=E.shadow.curve (C.f x)) ∧
      ∀ b, ∀ᶠ x in 𝓝 (chordVisit D k b),
        A.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve x))=E.shadow.curve (C.f x) := by
  obtain ⟨L,S,ls,sc,clear,sup,edge,tip⟩ := P.attach_incoming C ow ov tw tv intD clock speed k spec
  let M := P.H.trans L
  let x₀ := chordVisit D k false
  let x₁ := chordVisit D k true
  let u := D.prev x₀
  have ux : u<x₀ := D.prev_lt (intD _)
  let a := fun x => E.shadow.curve (C.f (x+x₀))
  let b := fun x => M.homeomorph 1 (D.shadow.curve (x+x₁))
  let c := fun x => E.shadow.curve (C.f (x+x₁))
  have sm : SmoothEnd M := P.smooth.trans ls
  have pos : PositiveEnd M := PositiveEnd.trans P.smooth ls P.positive (positive_of_supported ls sc sup)
  obtain ⟨ab,ac,orient⟩ := C.leaf_tip_determinant k M sm pos ow ov sign tip
  have as_ : ContDiff ℝ ∞ a := E.shadow.smooth.comp (clock.comp (contDiff_id.add contDiff_const))
  have bs : ContDiff ℝ ∞ b := sm.1.comp (D.shadow.smooth.comp (contDiff_id.add contDiff_const))
  have cs : ContDiff ℝ ∞ c := E.shadow.smooth.comp (clock.comp (contDiff_id.add contDiff_const))
  have prm {x : ℝ} (hx : x ∈ Icc (u-x₀) 0) : x+x₀ ∈ D.incoming k :=
    ⟨by change u ≤ x+x₀; linarith [hx.1],by change x+x₀≤x₀; linarith [hx.2]⟩
  have ai : InjOn a (Icc (u-x₀) 0) := by
    intro x hx y hy eq
    have h := E.incoming_embeds ov tv (r k) ((C.incoming_iff k _).mp (prm hx))
      ((C.incoming_iff k _).mp (prm hy)) eq
    exact add_right_cancel (C.f.injective h)
  let K := E.forest (s.image r)
  have kc : IsCompact K := E.forest_compact _
  have notOld : a 0 ∉ K := by
    have h := (P.toPartial.clear_next ow ov tw tv k (fun j h => (spec j).mp h) (u := x₀) ⟨ux,le_rfl⟩).2
    simpa [a] using h
  obtain ⟨R,T,rs,tc,avoid,rsup,fix,arm0,arm1⟩ := repair_free_tip a b c
    (as_.hasStrictDerivAt (by simp)) (bs.hasStrictDerivAt (by simp)) (cs.hasStrictDerivAt (by simp))
    (Eventually.of_forall fun _ => as_.contDiffAt) (Eventually.of_forall fun _ => bs.contDiffAt)
    (Eventually.of_forall fun _ => cs.contDiffAt) ab ac orient (show u-x₀≤0 by linarith)
    as_.continuous.continuousOn ai (kc.isClosed.isOpen_compl.mem_nhds notOld)
  have first : ∀ᶠ x in 𝓝 x₀, R.homeomorph 1 (E.shadow.curve (C.f x)) = E.shadow.curve (C.f x) :=
    move_center_germ.mp (arm0.mono (fun _ h => h 1))
  have prior : Disjoint T K := Set.disjoint_left.mpr (fun _ h => avoid h)
  refine ⟨L.trans R,S∪T,ls.trans rs,sc.union tc,clear.union_left prior,?_,?_,?_⟩
  · intro v x hx
    change R.homeomorph v (L.homeomorph v x) = _
    rw [sup v x (fun h => hx (Or.inl h)),rsup v x (fun h => hx (Or.inr h))]
  · intro x hx
    change R.homeomorph 1 (L.homeomorph 1 (P.H.homeomorph 1 (D.shadow.curve x))) = _
    rw [edge x hx]
    have h : x-x₀ ∈ Icc (u-x₀) 0 := ⟨sub_le_sub_right hx.1 _,sub_nonpos.mpr hx.2⟩
    simpa only [a,sub_add_cancel] using fix 1 (x-x₀) h
  · intro e
    cases e
    · filter_upwards [tip,first] with x hx hy
      exact (congrArg (R.homeomorph 1) hx).trans hy
    · exact move_center_germ.mp arm1

end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
#print axioms KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Stage.attach_edge_and_branches
