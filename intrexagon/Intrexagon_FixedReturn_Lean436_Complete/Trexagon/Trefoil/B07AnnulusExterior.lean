import TrexagonCompat
import Trefoil.B07CapPasting

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

abbrev TubeChart := Plane × Angle → Space

noncomputable def track (P : TubeChart) (x : ℝ) (w : Angle) := P ((x,0),w)
noncomputable def tubeClosed (P : TubeChart) := P '' ((closedBall (0:Plane) 2) ×ˢ (univ : Set Angle))
noncomputable def tubeInterior (P : TubeChart) := P '' ((ball (0:Plane) 2) ×ˢ (univ : Set Angle))

theorem closed_iff (P : TubeChart) (ep : IsOpenEmbedding P) (q : Plane × Angle) :
    P q∈tubeClosed P ↔ ‖q.1‖≤2 := by
  constructor
  · rintro ⟨p,h,eq⟩; obtain rfl := ep.injective eq; exact mem_closedBall_zero_iff.mp h.1
  · intro h; exact ⟨_,⟨mem_closedBall_zero_iff.mpr h,mem_univ _⟩,rfl⟩

theorem interior_iff (P : TubeChart) (ep : IsOpenEmbedding P) (q : Plane × Angle) :
    P q∈tubeInterior P ↔ ‖q.1‖<2 := by
  constructor
  · rintro ⟨p,h,eq⟩; obtain rfl := ep.injective eq; exact mem_ball_zero_iff.mp h.1
  · intro h; exact ⟨_,⟨mem_ball_zero_iff.mpr h,mem_univ _⟩,rfl⟩

theorem tubeInterior_sub (P : TubeChart) : tubeInterior P ⊆ tubeClosed P :=
  image_mono (prod_mono ball_subset_closedBall Subset.rfl)

private noncomputable def expand (x : Plane) : Plane := (max 1 (2/‖x‖)) • x

private theorem expand_fixed {p : Plane} (h : 2≤‖p‖) : expand p=p := by
  have pos : 0<‖p‖ := by linarith
  rw [expand,max_eq_left ((div_le_iff₀ pos).mpr (by simpa using! h)),one_smul]

private theorem expand_far {p : Plane} (h : p≠0) : 2≤‖expand p‖ := by
  have pos := norm_pos_iff.mpr h
  have nonneg : 0≤ max 1 (2/‖p‖) := le_trans zero_le_one (le_max_left ..)
  rw [expand,norm_smul,Real.norm_of_nonneg nonneg]
  calc 2 = (2/‖p‖)*‖p‖ := (div_mul_cancel₀ _ pos.ne').symm
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) pos.le

private theorem expand_at {p : Plane} (h : p≠0) : ContinuousAt expand p := by
  unfold expand
  exact (continuousAt_const.max (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr h))).smul continuousAt_id

private noncomputable def retract (P : TubeChart) (x : Space) : Space := by
  classical
  exact if h : x∈range P then P (expand (Classical.choose h).1,(Classical.choose h).2) else x

private theorem retract_chart (P : TubeChart) (ep : IsOpenEmbedding P) (p : Plane × Angle) :
    retract P (P p)=P (expand p.1,p.2) := by
  classical
  have hp : P p∈range P := mem_range_self _
  have eq : Classical.choose hp=p := ep.injective (Classical.choose_spec hp)
  simp [retract,hp,eq]

private theorem retract_fixed (P : TubeChart) (ep : IsOpenEmbedding P) {x : Space} (h : x∉tubeClosed P) :
    retract P x=x := by
  classical
  by_cases hc : x∈range P
  · obtain ⟨p,rfl⟩ := hc
    have far : 2<‖p.1‖ := lt_of_not_ge (fun le => h ((closed_iff P ep p).mpr le))
    rw [retract_chart P ep,expand_fixed far.le]
  · simp [retract,hc]

private theorem retract_at (P : TubeChart) (ep : IsOpenEmbedding P) {x : Space}
    (h : x∉range (track P 0)) : ContinuousAt (retract P) x := by
  classical
  by_cases hc : x∈range P
  · obtain ⟨p,rfl⟩ := hc
    have nz : p.1≠0 := fun eq => h ⟨p.2,by cases p; exact congrArg P (Prod.ext eq.symm rfl)⟩
    apply ep.continuousAt_iff.mp
    have ce := ep.continuous.continuousAt.comp
      (((expand_at nz).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
    exact (show retract P ∘ P = fun q => P (expand q.1,q.2) from funext (retract_chart P ep)) ▸ ce
  · have compact : IsCompact (tubeClosed P) :=
      ((isCompact_closedBall (0:Plane) 2).prod (isCompact_univ (X:=Angle))).image ep.continuous
    have hT : x∉tubeClosed P := fun ⟨p,_,e⟩ => hc ⟨p,e⟩
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hT] with y hy
    exact retract_fixed P ep hy

private theorem retract_far (P : TubeChart) (ep : IsOpenEmbedding P) {x : Space} (h : x∉range (track P 0)) :
    retract P x∉tubeInterior P := by
  classical
  by_cases hc : x∈range P
  · obtain ⟨p,rfl⟩ := hc
    have nz : p.1≠0 := fun eq => h ⟨p.2,by cases p; exact congrArg P (Prod.ext eq.symm rfl)⟩
    rw [retract_chart P ep,interior_iff P ep]; exact not_lt_of_ge (expand_far nz)
  · rw [retract, dif_neg hc]; exact fun ⟨p,_,e⟩ => hc ⟨p,e⟩

noncomputable def ExteriorFilling (P : TubeChart) : Prop :=
  ∃ g : RoundDisk → Space, Continuous g ∧ (∀ w, g (boundaryPoint w)=track P 2 w) ∧
    ∀ z, g z∉tubeInterior P

theorem exterior_filling_of_split (P : TubeChart) (ep : IsOpenEmbedding P)
    (split : SphereSeparated (range (track P 1)) (range (track P 0))) : ExteriorFilling P := by
  obtain ⟨W,r,rp,inside,outside⟩ := split
  let f (p : Cylinder) : Space := if 2*p.1.val≤1 then
    W.symm ((2*p.1.val) • W (track P 1 p.2)) else track P (2*p.1.val) p.2
  have ct (x : ℝ) : Continuous (track P x) := ep.continuous.comp (continuous_const.prodMk continuous_id)
  have c1 : Continuous (fun p : Cylinder => 2*p.1.val) := by fun_prop
  have csky : Continuous (fun p : Cylinder => W.symm ((2*p.1.val) • W (track P 1 p.2))) :=
    W.symm.continuous.comp (c1.smul (W.continuous.comp ((ct 1).comp continuous_snd)))
  have cside : Continuous (fun p : Cylinder => track P (2*p.1.val) p.2) :=
    ep.continuous.comp ((c1.prodMk continuous_const).prodMk continuous_snd)
  have cf : Continuous f := csky.if_le cside c1 continuous_const (fun p eq => by
    change 2*p.1.val=1 at eq; rw [eq,one_smul,W.symm_apply_apply])
  have safe (p : Cylinder) : f p∉range (track P 0) := by
    intro ⟨w,hw⟩
    by_cases le : 2*p.1.val≤1
    · have bound := mem_ball_zero_iff.mp (inside (mem_range_self p.2))
      have excluded := outside (mem_range_self w)
      apply excluded
      rw [hw,show f p=W.symm ((2*p.1.val) • W (track P 1 p.2)) from if_pos le,W.apply_symm_apply]
      apply mem_closedBall_zero_iff.mpr
      rw [norm_smul,Real.norm_of_nonneg (by linarith [p.1.property.1] : 0≤2*p.1.val)]
      exact (mul_le_of_le_one_left (norm_nonneg _) le).trans bound.le
    · rw [show f p=track P (2*p.1.val) p.2 from if_neg le] at hw
      have bad : (0:ℝ)=2*p.1.val := congrArg (fun q : Plane × Angle => q.1.1) (ep.injective hw)
      linarith
  have cR : Continuous (retract P ∘ f) := continuous_iff_continuousAt.mpr
    (fun p => (retract_at P ep (safe p)).comp cf.continuousAt)
  obtain ⟨g,cg,hg⟩ := fill_from_cone (retract P ∘ f) cR (fun w v => by simp [Function.comp_def,f])
  refine ⟨g,cg,fun w => ?_,fun z => ?_⟩
  · rw [←diskRay_one w,hg]; change retract P (f (1,w))=track P 2 w
    have endeq : f (1,w)=track P 2 w := by norm_num [f]
    rw [endeq]; unfold track; rw [retract_chart P ep,expand_fixed]
    change 2≤max |(2:ℝ)| |(0:ℝ)|; norm_num
  · obtain ⟨p,rfl⟩ := diskRay_onto z
    rw [hg]; exact retract_far P ep (safe p)

end
end TrexagonTransfer.BandAnnulus
