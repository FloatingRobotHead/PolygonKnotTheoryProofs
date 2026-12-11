import SmoothPlaneGermExtension
namespace KnotRemanence.MarkedPlane
open Set Filter Topology
open scoped ContDiff
noncomputable section
private theorem smooth_chart (f g : ℝ → ProjectionPlane) (s t : ℝ) (u v : ProjectionPlane)
    (hf : HasStrictDerivAt f u s) (hg : HasStrictDerivAt g v t)
    (sf : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ ∞ f x) (sg : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ g y)
    (he : f s = g t) (hd : pullPlaneDet u v ≠ 0) :
    ∃ C : OpenPartialHomeomorph ProjectionPlane ProjectionPlane,
      (s,t) ∈ C.source ∧ C (s,t) = f s ∧
      (∀ x, C (x,t) = f x) ∧ (∀ y, C (s,y) = g y) ∧
      HasStrictFDerivAt (C : ProjectionPlane → ProjectionPlane)
        (crossingTangentFrame u v hd : ProjectionPlane →L[ℝ] ProjectionPlane) (s,t) ∧
      (∀ᶠ z in 𝓝 (s,t), ContDiffAt ℝ ∞ (C : ProjectionPlane → ProjectionPlane) z) ∧
      (∀ᶠ z in 𝓝 (f s), ContDiffAt ℝ ∞ (C.symm : ProjectionPlane → ProjectionPlane) z) := by
  let F (z : ProjectionPlane) := f z.1 + g z.2 - g t
  have hF : HasStrictFDerivAt F (crossingTangentFrame u v hd : ProjectionPlane →L[ℝ] ProjectionPlane) (s,t) := by
    apply (((hf.hasStrictFDerivAt.comp (s,t) hasStrictFDerivAt_fst).add
      (hg.hasStrictFDerivAt.comp (s,t) hasStrictFDerivAt_snd)).sub_const (g t)).congr_fderiv
    ext <;> simp [crossingTangentFrame]
  let C := hF.toOpenPartialHomeomorph F
  have reg : ∀ᶠ z : ProjectionPlane in 𝓝 (s,t), ContDiffAt ℝ ∞ F z := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually sf,continuous_snd.continuousAt.tendsto.eventually sg] with z a b
    exact ((a.comp z contDiffAt_fst).add (b.comp z contDiffAt_snd)).sub contDiffAt_const
  have src : (s,t) ∈ C.source := hF.mem_toOpenPartialHomeomorph_source
  have ctr : C (s,t) = f s := add_sub_cancel_right _ _
  have tgt : f s ∈ C.target := ctr ▸ C.map_source src
  have center : C.symm (f s) = (s,t) := ctr ▸ C.left_inv src
  have tend : Tendsto C.symm (𝓝 (f s)) (𝓝 (s,t)) := by
    rw [←center]; exact (C.symm.continuousAt tgt).tendsto
  have inv : ∀ᶠ z in 𝓝 (s,t), fderiv ℝ F z ∈ Set.range ((↑) : (ProjectionPlane ≃L[ℝ] ProjectionPlane) → ProjectionPlane →L[ℝ] ProjectionPlane) := by
    have dh := (reg.self_of_nhds.continuousAt_fderiv (by simp)).tendsto
    rw [hF.hasFDerivAt.fderiv] at dh
    exact dh.eventually (crossingTangentFrame u v hd).nhds
  refine ⟨C,src,ctr,?_,?_,hF,reg,?_⟩
  · intro x
    exact add_sub_cancel_right _ _
  · intro y
    change f s + g y - g t = g y
    rw [he]
    abel

  · filter_upwards [tend.eventually reg,tend.eventually inv,C.open_target.mem_nhds tgt] with y sy iy yy
    obtain ⟨T,eT⟩ := iy
    apply C.contDiffAt_symm (f₀' := T) yy _ sy
    rw [eT]
    exact (sy.differentiableAt (by simp)).hasFDerivAt


/-- A common positive transversal frame yields a locally smooth comparison of the parametrized branch germs. -/
theorem smooth_transverse_comparison (f g p q : ℝ → ProjectionPlane) (s t : ℝ)
    (u v a b : ProjectionPlane)
    (hf : HasStrictDerivAt f u s) (hg : HasStrictDerivAt g v t)
    (hp : HasStrictDerivAt p a s) (hq : HasStrictDerivAt q b t)
    (sf : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ ∞ f x) (sg : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ g y)
    (sp : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ ∞ p x) (sq : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ q y)
    (hfg : f s = g t) (hpq : p s = q t) (hsgn : 0 < pullPlaneDet u v * pullPlaneDet a b) :
    ∃ H : OpenPartialHomeomorph ProjectionPlane ProjectionPlane,
      f s ∈ H.source ∧ H (f s) = p s ∧
      (∀ᶠ x in 𝓝 s, f x ∈ H.source ∧ H (f x) = p x) ∧
      (∀ᶠ y in 𝓝 t, g y ∈ H.source ∧ H (g y) = q y) ∧
      (∀ᶠ z in 𝓝 (f s), ContDiffAt ℝ ∞ (H : ProjectionPlane → ProjectionPlane) z) ∧
      ∃ T : ProjectionPlane ≃L[ℝ] ProjectionPlane,
        HasStrictFDerivAt (H : ProjectionPlane → ProjectionPlane) (T : ProjectionPlane →L[ℝ] ProjectionPlane) (f s) ∧
        ∀ l m, 0 < pullPlaneDet l m → 0 < pullPlaneDet (T l) (T m) := by
  have hn := (mul_ne_zero_iff.mp (ne_of_gt hsgn))
  obtain ⟨C,hC,hC₀,hCf,hCg,hCd,_,hI⟩ := smooth_chart f g s t u v hf hg sf sg hfg hn.1
  obtain ⟨D,hD,hD₀,hDp,hDq,hDd,hS,_⟩ := smooth_chart p q s t a b hp hq sp sq hpq hn.2
  let H := C.symm.trans D
  have hCD {z : ProjectionPlane} (hz : z ∈ C.source ∩ D.source) :
      C z ∈ H.source ∧ H (C z) = D z := by
    refine ⟨⟨C.map_source hz.1,?_⟩,?_⟩
    · change C.symm (C z) ∈ D.source
      simpa only [C.left_inv hz.1] using hz.2
    · change D (C.symm (C z)) = D z
      rw [C.left_inv hz.1]
  have hnh := (C.open_source.inter D.open_source).mem_nhds (⟨hC,hD⟩ : (s,t) ∈ C.source ∩ D.source)
  have h₁ : ∀ᶠ x in 𝓝 s, (x,t) ∈ C.source ∩ D.source :=
    (continuous_id.prodMk continuous_const).continuousAt hnh
  have h₂ : ∀ᶠ y in 𝓝 t, (s,y) ∈ C.source ∩ D.source :=
    (continuous_const.prodMk continuous_id).continuousAt hnh
  let U := crossingTangentFrame u v hn.1
  let V := crossingTangentFrame a b hn.2
  let T := U.symm.trans V
  refine ⟨H,hC₀ ▸ (hCD ⟨hC,hD⟩).1,hC₀ ▸ (hCD ⟨hC,hD⟩).2.trans hD₀,?_,?_,?_,T,?_,?_⟩
  · filter_upwards [h₁] with x hx
    simpa only [hCf,hDp] using hCD hx
  · filter_upwards [h₂] with y hy
    simpa only [hCg,hDq] using hCD hy
  · have ctr : C.symm (f s) = (s,t) := hC₀ ▸ C.left_inv hC
    have tgt : f s ∈ C.target := hC₀ ▸ C.map_source hC
    have tend : Tendsto C.symm (𝓝 (f s)) (𝓝 (s,t)) := ctr ▸ (C.symm.continuousAt tgt).tendsto
    filter_upwards [hI,tend.eventually hS] with z inv sm
    exact sm.comp z inv
  · have hInv := C.hasStrictFDerivAt_symm (f' := U) (C.map_source hC)
        (by simpa only [C.left_inv hC] using hCd)
    rw [hC₀] at hInv
    have hcenter : C.symm (f s) = (s,t) := hC₀ ▸ C.left_inv hC
    exact (hcenter.symm ▸ hDd).comp (f s) hInv
  · intro l m hm
    have huv := crossingTangentFrame_det u v hn.1 (U.symm l) (U.symm m)
    change pullPlaneDet (U (U.symm l)) (U (U.symm m)) = _ at huv
    rw [U.apply_symm_apply,U.apply_symm_apply] at huv
    change 0 < pullPlaneDet (V (U.symm l)) (V (U.symm m))
    rw [crossingTangentFrame_det]
    rcases mul_pos_iff.mp hsgn with h | h
    · exact mul_pos h.2 ((mul_pos_iff_of_pos_left h.1).mp (huv ▸ hm))
    · exact mul_pos_of_neg_of_neg h.2 (neg_of_mul_pos_right (huv ▸ hm) h.1.le)

theorem smooth_repair_transverse_axis (f g : ℝ → ProjectionPlane) {v w : ProjectionPlane}
    (df : HasStrictDerivAt f v 0) (dg : HasStrictDerivAt g w 0) (f0 : f 0=0) (g0 : g 0=0)
    (sf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x) (sg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x)
    (orient : 0<v.2*w.2) {u : Set ProjectionPlane} (hu : u∈𝓝 0) :
    ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧ (∀ᶠ t in 𝓝 (0:ℝ), H.homeomorph 1 (f t) = g t) ∧
      ∀ t x, x∉u ∨ x.2=0 → H.homeomorph t x=x := by
  let line := fun t : ℝ => ((t,0):ProjectionPlane)
  have dl : HasStrictDerivAt line (1,0) 0 :=
    (hasStrictDerivAt_id (0:ℝ)).prodMk (hasStrictDerivAt_const (0:ℝ) (0:ℝ))
  have sl : ∀ᶠ x in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ line x := Eventually.of_forall fun _ => contDiffAt_id.prodMk contDiffAt_const
  obtain ⟨C,_,ctr,ax,fg,sm,T,dt,dir⟩ := smooth_transverse_comparison line f line g 0 0 _ _ _ _
    dl df dl dg sl sf sl sg (show (0:ProjectionPlane)=f 0 from f0.symm) (show (0:ProjectionPlane)=g 0 from g0.symm)
    (by simpa [pullPlaneDet] using orient)
  have c0 : C (0:ProjectionPlane)=0 := ctr
  have dc : HasStrictFDerivAt (C : ProjectionPlane → ProjectionPlane) T.toContinuousLinearMap 0 := dt
  have same : (fun t => C (line t)) =ᶠ[𝓝 0] line := ax.mono (fun _ h => h.2)
  have first : T (1,0)=(1,0) := by
    have h := dc.hasFDerivAt.comp_hasDerivAt (f:=line) 0 dl.hasDerivAt
    exact h.unique (dl.hasDerivAt.congr_of_eventuallyEq same)
  have allLine : ∀ᶠ x in 𝓝 (0:ProjectionPlane), x.2=0 → C x=x := by
    have tend : Tendsto (fun x : ProjectionPlane => x.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [tend.eventually same] with x hx z
    have eq : line x.1 = x := Prod.ext rfl z.symm
    simpa only [eq] using hx
  obtain ⟨H,hSmooth,h,out⟩ := smooth_axis_germ hu _ T c0 dc sm (dir (1,0) (0,1) (by norm_num [pullPlaneDet])) allLine first
  have tend : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f0] using df.hasDerivAt.continuousAt.tendsto
  exact ⟨H,hSmooth,by filter_upwards [tend.eventually h,fg] with t a b using a.trans b.2,out⟩


/-- The first pair of branches may be moved together when a new tree root
has no previously fixed incident edge. The motion is supported in u. -/
theorem smooth_root_branches (f g p q : ℝ → ProjectionPlane)
    {v w v' w' : ProjectionPlane}
    (df : HasStrictDerivAt f v 0) (dg : HasStrictDerivAt g w 0)
    (dp : HasStrictDerivAt p v' 0) (dq : HasStrictDerivAt q w' 0)
    (sf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x) (sg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x)
    (sp : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ p x) (sq : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x)
    (f0 : f 0=0) (g0 : g 0=0) (p0 : p 0=0) (q0 : q 0=0)
    (orient : 0<pullPlaneDet v w*pullPlaneDet v' w') {u : Set ProjectionPlane} (hu : u∈𝓝 0) :
    ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧
      (∀ᶠ t in 𝓝 (0:ℝ), H.homeomorph 1 (f t) = p t) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), H.homeomorph 1 (g t) = q t) ∧
      ∀ t x, x∉u → H.homeomorph t x=x := by
  obtain ⟨C,_,ctr,first,second,smooth,T,der,pos⟩ :=
    smooth_transverse_comparison f g p q 0 0 _ _ _ _ df dg dp dq sf sg sp sq
      (f0.trans g0.symm) (p0.trans q0.symm) orient
  rw [f0,p0] at ctr
  rw [f0] at der smooth
  obtain ⟨H,hs,near,out⟩ := smooth_positive_germ hu _ T ctr der smooth (pos (1,0) (0,1) (by norm_num [pullPlaneDet]))
  have tf : Tendsto f (𝓝 0) (𝓝 0) := f0 ▸ df.hasDerivAt.continuousAt.tendsto
  have tg : Tendsto g (𝓝 0) (𝓝 0) := g0 ▸ dg.hasDerivAt.continuousAt.tendsto
  exact ⟨H,hs,by filter_upwards [tf.eventually near,first] with x h k using h.trans k.2,
    by filter_upwards [tg.eventually near,second] with x h k using h.trans k.2,fun t x hx => out t x (Or.inl hx)⟩

#print axioms smooth_root_branches
#print axioms smooth_transverse_comparison
#print axioms smooth_repair_transverse_axis
end
end KnotRemanence.MarkedPlane
