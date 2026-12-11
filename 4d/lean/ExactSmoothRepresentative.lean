import TailClockMotion
namespace KnotRemanence.Oriented.Progress
open Set Filter Topology PolygonRounding
open scoped ContDiff
noncomputable section

/-- A smooth increasing change of long parameter preserves the complete signed diagram
provided it is the identity on the ends. -/
theorem diagram_of_positive_time {J : Type*} {B : DiagramData J} {f : ℝ → PullSpace}
    (rep : RealizesLongDiagram f B) (q : ℝ ≃o ℝ) (sm : ContDiff ℝ ∞ q.symm)
    (pos : ∀ s, 0 < deriv q.symm s) (S : ℝ) (ends : ∀ s, S ≤ |s| → q s = s) :
    RealizesLongDiagram (f ∘ q.symm) B := by
  obtain ⟨emb,⟨r,tail⟩,τ,inj,before,pair,sign,complete⟩ := rep
  let σ := q ∘ τ
  have ev (b) : q.symm (σ b) = τ b := q.symm_apply_apply _
  refine ⟨emb.comp q.symm.toHomeomorph.isEmbedding,⟨max r S,?_⟩,σ,q.injective.comp inj,?_,?_,?_,?_⟩
  · intro t ht
    have fix : q.symm t = t := q.injective (by rw [q.apply_symm_apply,ends _ ((le_max_right ..).trans ht)])
    change f (q.symm t) = _; rw [fix]; exact tail _ ((le_max_left ..).trans ht)
  · intro a b; exact (before a b).trans q.lt_iff_lt.symm
  · intro b; simpa only [Function.comp_apply,ev] using pair b
  · intro b
    obtain ⟨u,v,du,dv,tr,dir,sg⟩ := sign b
    let α := deriv q.symm (σ (b,false))
    let β := deriv q.symm (σ (b,true))
    have mulpos : 0 < α*β := mul_pos (pos _) (pos _)
    rw [← ev (b,false)] at du
    rw [← ev (b,true)] at dv
    have de : pullPlaneDet (α • u) (β • v) = (α*β)*pullPlaneDet u v := by
      change (α*u.1)*(β*v.2)-(α*u.2)*(β*v.1) = (α*β)*(u.1*v.2-u.2*v.1); ring
    refine ⟨α • u,β • v,du.scomp _ ((sm.differentiable (by simp) _).hasDerivAt),
      dv.scomp _ ((sm.differentiable (by simp) _).hasDerivAt),?_,?_,?_⟩
    · rw [de]; exact mul_ne_zero mulpos.ne' tr
    · simpa only [Function.comp_apply,ev] using dir
    · simp only [Function.comp_apply,ev,de,mul_left_comm _ (α*β),mul_pos_iff_of_pos_left mulpos]
      exact sg
  · intro s t ne eq
    obtain ⟨b,o,hs,ht⟩ := complete _ _ (q.symm.injective.ne ne) eq
    exact ⟨b,o,(q.apply_symm_apply s).symm.trans (congrArg q hs),
      (q.apply_symm_apply t).symm.trans (congrArg q ht)⟩

private theorem large_box {f : ℝ → PullSpace} (cont : Continuous f)
    (r : ℝ) (tail : ∀ s, r ≤ |s| → f s = pullPoint s 0 0) :
    ∃ R : ℝ, 6 ≤ R ∧ r ≤ R ∧ ∀ s, |s| ≤ R → ∀ i, |f s i| ≤ R := by
  let a := max r 6
  have hp : 0 ≤ a := (show (0:ℝ) ≤ 6 by norm_num).trans (le_max_right ..)
  obtain ⟨z,_,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -a ≤ a by linarith)) cont.norm.continuousOn
  refine ⟨max a ‖f z‖,(le_max_right r 6).trans (le_max_left ..),
    (le_max_left r 6).trans (le_max_left ..),?_⟩
  intro s hs i
  by_cases h : |s| ≤ a
  · exact (norm_le_pi_norm (f s) i).trans ((hm (abs_le.mp h)).trans (le_max_right ..))
  · rw [tail s ((le_max_left r 6).trans (le_of_not_ge h))]
    fin_cases i
    · exact hs
    · change |(0:ℝ)| ≤ _; rw [abs_zero]; exact hp.trans (le_max_left ..)
    · change |(0:ℝ)| ≤ _; rw [abs_zero]; exact hp.trans (le_max_left ..)

/-- Extend a parameter change supported on straight tails by an actual
ambient isotopy. The entire knot body is fixed by its endpoint. -/
private theorem end_action {f : ℝ → PullSpace} {r R : ℝ} (hR : 0 ≤ R) (bound : r ≤ R)
    (tail : ∀ s, r ≤ |s| → f s = pullPoint s 0 0)
    (box : ∀ s, |s| ≤ R → ∀ i, |f s i| ≤ R)
    (a : ℝ ≃o ℝ) (fixed : ∀ s, |s| ≤ R → a s = s) :
    ∀ s, (tailMotion a.toHomeomorph).homeomorph 1 (f s) = f (a s) := by
  have fi (s : ℝ) (hs : |s| ≤ R) : a.symm s = s :=
    a.injective (by rw [a.apply_symm_apply,fixed s hs])
  have left := fixed (-R) (by simp [abs_of_nonneg hR])
  have right := fixed R (by simp [abs_of_nonneg hR])
  intro s
  rw [tailMotion_end]
  change pullPoint (a (f s 0)) (f s 1) (a.symm (f s 2)) = f (a s)
  by_cases h : |s| ≤ R
  · rw [fixed s h, fixed _ (box _ h 0),fi _ (box _ h 2)]
    exact pullPoint_of_pullProjection _
  · have big := le_of_not_ge h
    have big' : R ≤ |a s| := by
      rcases le_abs.mp big with pos|neg
      · exact le_abs.mpr (Or.inl (right ▸ a.monotone pos))
      · have h' := a.monotone (show s ≤ -R by linarith)
        rw [left] at h'
        exact le_abs.mpr (Or.inr (by linarith))
    rw [tail _ (bound.trans big),tail _ (bound.trans big')]
    change pullPoint (a s) 0 (a.symm 0) = _
    rw [fi 0 (by simpa using hR)]

/-- The original project endpoint. The smooth model, the diagram and the
canonical pointwise closure certificate all refer to the very same function. -/
theorem smooth_representative (T : DeletionTest) : Nonempty (SmoothRepresentative T) := by
  obtain ⟨M⟩ := rounded_representative T
  obtain ⟨r,tail⟩ := M.diagram.2.1
  obtain ⟨R,hR,bound,box⟩ := large_box M.smooth.continuous r tail
  let q := smoothToExact hR
  let k := smoothToOld hR
  let a := k.trans q.symm
  have fixed (s : ℝ) (hs : |s| ≤ R) : a s = s := by
    change q.symm (k s) = s
    rw [show k s = q s from twoTimes_core hR hs,q.symm_apply_apply]
  have act := end_action (show 0 ≤ R by linarith) bound tail box a fixed
  have si : ContDiff ℝ ∞ q.symm := inverseTime_smooth hR
  have pos : ∀ t, 0 < deriv q.symm t := inverseTime_speed hR
  have reg (t : ℝ) : deriv (pullProjection ∘ (M.f ∘ q.symm)) t ≠ 0 := by
    have sd : ContDiff ℝ ∞ (pullProjection ∘ M.f) :=
      ((contDiff_pi.mp M.smooth) 0).prodMk ((contDiff_pi.mp M.smooth) 1)
    have h := ((sd.differentiable (by simp) (q.symm t)).hasDerivAt).scomp t ((si.differentiable (by simp) t).hasDerivAt)
    exact h.deriv.symm ▸ smul_ne_zero (pos t).ne' (M.regular (q.symm t))
  refine ⟨⟨M.f ∘ q.symm,M.smooth.comp si,reg,
    diagram_of_positive_time M.diagram q si pos (R+1) (fun _ h => exactTime_tail hR h),?_⟩⟩
  obtain ⟨c,H,cut,closed⟩ := M.closure
  refine ⟨c,R,by linarith,H.trans (tailMotion a.toHomeomorph).onePoint,?_,?_⟩
  · change (tailMotion a.toHomeomorph).onePoint.homeomorph 1 (H.homeomorph 1 _) = _
    rw [cut]; rfl
  · intro t
    have ck : longCutClock R t = smoothClock (k.symm t) := by
      have e : longCutClock R (k (k.symm t)) = smoothClock (k.symm t) := clock_toOld (by linarith) _
      rwa [k.apply_symm_apply] at e
    change (tailMotion a.toHomeomorph).onePoint.homeomorph 1 (H.homeomorph 1 _) = _
    rw [ck,closed]
    change ((tailMotion a.toHomeomorph).homeomorph 1 (M.f (k.symm t)) : OnePoint PullSpace) = _
    rw [act]; change (M.f (q.symm (k (k.symm t))) : OnePoint PullSpace) = _
    rw [k.apply_symm_apply]; rfl

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

/-- Apply the original manuscript reduction with its C2 hypothesis discharged. -/
theorem manuscript_after_c2 {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (input : 1 ≤ d → Invariant v → HasOrder (system d) v →
      ∃ value : (ℝ → PullSpace) → G,
        (∀ T (M : SmoothRepresentative T), value M.f = extended (fun K => v K - v unknot) T.curve) ∧
        ∀ (batch : Finset DeletionTest) (models : ∀ T ∈ batch, SmoothRepresentative T),
          ∃ w : ArrowShape → G, ∀ T (h : T ∈ batch), value (models T h).f = shapeValue w d T.diagram) :
    Manuscript4d d v :=
  manuscript_of_smooth_polygon_batches d v smooth_representative input

#print axioms smooth_representative
#print axioms manuscript_after_c2
end
end KnotRemanence.Oriented.Progress
