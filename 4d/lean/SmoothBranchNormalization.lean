import SmoothTransverseGerms
namespace KnotRemanence.MarkedPlane
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- A global smooth orientation-compatible coordinate frame for a regular arc and
two transversal germs. The common arc becomes the oriented horizontal axis and
the other two branches have the same upward/downward orientation in this frame. -/
theorem normalize_transverse_branches (a b c : ℝ → ProjectionPlane) {w v z : ProjectionPlane}
    (da : HasStrictDerivAt a w 0) (db : HasStrictDerivAt b v 0) (dc : HasStrictDerivAt c z 0)
    (sa : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ a x) (sb : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ b x)
    (ab : a 0=b 0) (ac : a 0=c 0) (orient : 0 < pullPlaneDet w v * pullPlaneDet w z) :
    ∃ Φ : ProjectionPlane ≃ₜ ProjectionPlane, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      Φ (a 0)=0 ∧ (∀ᶠ t in 𝓝 (0:ℝ), Φ (a t)=(t,0)) ∧ ∃ V Z : ProjectionPlane,
        HasStrictDerivAt (Φ ∘ b) V 0 ∧ HasStrictDerivAt (Φ ∘ c) Z 0 ∧ 0<V.2*Z.2 := by
  let k := pullPlaneDet w v
  have hk : k ≠ 0 := (mul_ne_zero_iff.mp orient.ne').1
  let center := a 0
  let F := fun x : ℝ => a x-center
  let G := fun x : ℝ => b x-center
  let h := fun x : ℝ => ((x,0):ProjectionPlane)
  let j := fun x : ℝ => ((0,k*x):ProjectionPlane)
  have dh : HasStrictDerivAt h (1,0) 0 := (hasStrictDerivAt_id (0:ℝ)).prodMk (hasStrictDerivAt_const 0 0)
  have dj : HasStrictDerivAt j (0,k) 0 := (hasStrictDerivAt_const 0 0).prodMk
    (by simpa only [id_eq,mul_one] using (hasStrictDerivAt_id (0:ℝ)).const_mul k)
  have dF : HasStrictDerivAt F w 0 := da.sub_const _
  have dG : HasStrictDerivAt G v 0 := db.sub_const _
  have g0 : G 0=0 := by simp only [G,center,←ab,sub_self]
  have target : 0 < pullPlaneDet w v * pullPlaneDet (1,0) (0,k) := by
    simpa [pullPlaneDet,k] using hk
  obtain ⟨H,sm,ates,along,_⟩ := smooth_root_branches F G h j dF dG dh dj
    (sa.mono fun x u => u.sub contDiffAt_const) (sb.mono fun x u => u.sub contDiffAt_const)
    (Eventually.of_forall (fun _ => contDiffAt_id.prodMk contDiffAt_const))
    (Eventually.of_forall (fun _ => contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id)))
    (sub_self _) g0 rfl (by simp [j]) target (univ_mem : (univ : Set ProjectionPlane) ∈ 𝓝 0)
  let J := (Homeomorph.addRight (-center)).trans (H.homeomorph 1)
  have Ji (x : ProjectionPlane) : J x = H.homeomorph 1 (x-center) := by rw [sub_eq_add_neg];rfl
  have ss : ContDiff ℝ ∞ J := sm.1.comp (contDiff_id.add contDiff_const)
  have si : ContDiff ℝ ∞ J.symm := sm.2.add contDiff_const
  have aline : ∀ᶠ t in 𝓝 (0:ℝ), J (a t)=(t,0) := ates
  have bline : ∀ᶠ t in 𝓝 (0:ℝ), J (b t)=(0,k*t) := along
  let L := fderiv ℝ J center
  have dJ : HasStrictFDerivAt J L center := ss.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have dJa := dJ.comp_hasStrictDerivAt 0 da
  have dJb := dJ.comp_hasStrictDerivAt_of_eq 0 db ab
  have dJc := dJ.comp_hasStrictDerivAt_of_eq 0 dc ac
  have lw : L w = (1,0) := dJa.hasDerivAt.unique (dh.hasDerivAt.congr_of_eventuallyEq aline)
  have lv : L v = (0,k) := dJb.hasDerivAt.unique (dj.hasDerivAt.congr_of_eventuallyEq bline)
  have coeff := (crossingTangentFrame w v hk).apply_symm_apply z
  let r := ((crossingTangentFrame w v hk).symm z).1
  let s := ((crossingTangentFrame w v hk).symm z).2
  have linear : r • w + s • v = z := coeff
  have lz := congrArg L linear
  rw [map_add,map_smul,map_smul,lw,lv] at lz
  have y : (L z).2 = s*k := (congrArg Prod.snd lz.symm).trans (by simp)
  refine ⟨J,ss,si,aline.self_of_nhds,aline,L v,L z,dJb,dJc,?_⟩
  rw [lv,y]
  change 0 < k * (((w.1*z.2-w.2*z.1)/k)*k)
  rw [div_mul_cancel₀ _ hk]
  simpa [k,pullPlaneDet,mul_comm] using orient

#print axioms normalize_transverse_branches
end
end KnotRemanence.MarkedPlane
