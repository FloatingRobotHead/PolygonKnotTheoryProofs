import GlobalCrossingNeighborhoods
import PhysicalReduction
namespace KnotRemanence.Oriented.PullValue
open Set Filter Topology GPVPositionedWord
noncomputable section

/-- The geometric index of a singular chord in the displayed periodic shadow. -/
def Drawing.chordIndex {W : GPVPositionedWord} {sg : ℕ → Bool}
    (D : Drawing W sg) (i : W.chordLabels) : Fin D.count :=
  D.labels ⟨i.val,Finset.mem_union.mpr (Or.inr i.property)⟩

theorem Drawing.chordIndex_injective {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg) :
    Function.Injective D.chordIndex := by
  intro i j h
  exact Subtype.ext (congrArg (fun z : W.ActiveLabel => z.val) (D.labels.injective h))

theorem Drawing.chord_sign {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)
    (ho : W.Ordered) (i : W.chordLabels) : sg i.val = detBit D.shadow (D.chordIndex i) := by
  have no : i.val ∉ W.arrows := by
    intro h
    have both := Finset.mem_inter.mpr ⟨h,i.property⟩
    rw [ho.1] at both; exact Finset.notMem_empty _ both
  have h := D.shows.sign ⟨i.val,Finset.mem_union.mpr (Or.inr i.property)⟩
  simpa [correctMark,GPVPositionedWord.mixed,no,Drawing.chordIndex] using h

private theorem center_injective {n : ℕ} (S : OneHole.PeriodicShadow n) :
    Function.Injective (fun i => S.curve (S.visit (i,false))) := by
  intro i j h
  by_contra ij
  have ne : S.visit (i,false) ≠ S.visit (j,false) := S.distinct.ne (by simp [ij])
  obtain ⟨a,e,ha,hb⟩ := S.complete _ (S.inPeriod _) _ (S.inPeriod _) ne h
  have ea := Prod.mk.inj (S.distinct ha)
  have eb := Prod.mk.inj (S.distinct hb)
  exact ij (ea.1.trans eb.1.symm)

private def arc {n : ℕ} (S : OneHole.PeriodicShadow n) (i : Fin n) (e : Bool) (x : ℝ) :=
  S.curve (x + S.visit (i,e))

private theorem arc_strict {n : ℕ} (S : OneHole.PeriodicShadow n) (i : Fin n) (e : Bool) :
    HasStrictDerivAt (arc S i e) (deriv S.curve (S.visit (i,e))) 0 := by
  have d : HasStrictDerivAt S.curve (deriv S.curve (S.visit (i,e))) (0+S.visit (i,e)) := by
    simpa only [zero_add] using S.smooth.hasStrictDerivAt (x := S.visit (i,e)) (by simp)
  have h := d.scomp 0 ((hasStrictDerivAt_id 0).add_const (S.visit (i,e)))
  rw [one_smul] at h
  exact h

/-- For two physical drawings, equality of the signed chord bits alone
produces one global plane ambient motion matching both entire parametrized
branch germs of each matched singular crossing. -/
theorem Drawing.align_chord_germs {W V : GPVPositionedWord} {sg tg : ℕ → Bool}
    (D : Drawing W sg) (E : Drawing V tg) (ow : W.Ordered) (ov : V.Ordered)
    (e : W.chordLabels ≃ V.chordLabels) (sign : ∀ i : W.chordLabels, sg i.val = tg (e i).val) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i (b : Bool), ∀ᶠ x in 𝓝 (0:ℝ),
      H.homeomorph 1 (D.shadow.curve (x+D.shadow.visit (D.chordIndex i,b))) =
        E.shadow.curve (x+E.shadow.visit (E.chordIndex (e i),b)) := by
  let I := D.chordIndex
  let J := E.chordIndex ∘ e
  let F i := arc D.shadow (I i)
  let G i := arc E.shadow (J i)
  let A i b := deriv D.shadow.curve (D.shadow.visit (I i,b))
  let B i b := deriv E.shadow.curve (E.shadow.visit (J i,b))
  have pos (i : W.chordLabels) : 0 < pullPlaneDet (A i false) (A i true)*pullPlaneDet (B i false) (B i true) := by
    have eq := (D.chord_sign ow i).symm.trans ((sign i).trans (E.chord_sign ov (e i)))
    change decide (0 < pullPlaneDet (A i false) (A i true)) = decide (0 < pullPlaneDet (B i false) (B i true)) at eq
    by_cases a : 0 < pullPlaneDet (A i false) (A i true)
    · exact mul_pos a (of_decide_eq_true (by simpa [a] using eq.symm))
    · have b : ¬0 < pullPlaneDet (B i false) (B i true) := of_decide_eq_false (by simpa [a] using eq.symm)
      exact mul_pos_of_neg_of_neg ((lt_of_le_of_ne (le_of_not_gt a) (D.shadow.transverse _)))
        (lt_of_le_of_ne (le_of_not_gt b) (E.shadow.transverse _))
  have pf i : F i false 0 = F i true 0 := by simpa [F,arc] using D.shadow.pair (I i)
  have pg i : G i false 0 = G i true 0 := by simpa [G,arc] using E.shadow.pair (J i)
  choose C _ ctr first second T diff dir using fun i => transverse_branch_comparison
    (F i false) (F i true) (G i false) (G i true) 0 0 _ _ _ _ (arc_strict _ _ _) (arc_strict _ _ _)
    (arc_strict _ _ _) (arc_strict _ _ _) (pf i) (pg i) (pos i)
  have src : Function.Injective (fun i => F i false 0) := by
    simpa [F,arc,I,Function.comp_def] using (center_injective D.shadow).comp D.chordIndex_injective
  have tgt : Function.Injective (fun i => G i false 0) := by
    simpa [G,arc,J,Function.comp_def] using
      (center_injective E.shadow).comp (E.chordIndex_injective.comp e.injective)
  obtain ⟨H,eq⟩ := MarkedPlane.extend_finite_positive_germs _ _ src tgt (fun i => C i) ctr T diff
    (fun i => dir i _ _ (by norm_num [pullPlaneDet]))
  refine ⟨H,fun i b => ?_⟩
  have c : F i b 0 = F i false 0 := by cases b <;> first | rfl | exact (pf i).symm
  have tend : Tendsto (F i b) (𝓝 0) (𝓝 (F i false 0)) := by
    simpa only [c] using (show HasStrictDerivAt (F i b) (A i b) 0 from arc_strict D.shadow (I i) b).hasDerivAt.continuousAt.tendsto
  have hb : ∀ᶠ x in 𝓝 (0:ℝ), C i (F i b x) = G i b x := by
    cases b
    · exact (first i).mono (fun _ h => h.2)
    · exact (second i).mono (fun _ h => h.2)
  filter_upwards [tend.eventually (eq i),hb] with x hx hy
  exact hx.trans hy

end
end KnotRemanence.Oriented.PullValue
#print axioms KnotRemanence.Oriented.PullValue.Drawing.align_chord_germs
