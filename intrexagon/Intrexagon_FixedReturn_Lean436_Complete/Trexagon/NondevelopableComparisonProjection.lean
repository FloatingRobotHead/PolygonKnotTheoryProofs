import TrexagonCompat
import NondevelopableAccessibleSides

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem projected_moving_chord_unique
    (x y z Ax Ay Az Bx By Bz : ℝ → ℝ) {j o b q p lj : ℝ}
    {avx avy avz bvx bvy bvz : ℝ}
    (fraction : q∈Ioo 0 1) (gap : b-o≠0) (nz : lj≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (whereP : p=(1-q)*o+q*b) (yj : y j=0) (_zj : z j=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=p*lj)
    (a0 : Ax 0=o) (ay0 : Ay 0=0) (az0 : Az 0=0)
    (b0 : Bx 0=b) (by0 : By 0=0) (bz0 : Bz 0=0)
    (dAx : HasStrictDerivAt Ax avx 0) (dAy : HasStrictDerivAt Ay avy 0)
    (dAz : HasDerivAt Az avz 0) (dBx : HasStrictDerivAt Bx bvx 0)
    (dBy : HasStrictDerivAt By bvy 0) (dBz : HasDerivAt Bz bvz 0) :
    ∃ u f : ℝ → ℝ, u 0=j ∧ f 0=q ∧ DifferentiableAt ℝ u 0 ∧
      DifferentiableAt ℝ f 0 ∧
      (∀ᶠ h in 𝓝 0, f h∈Ioo 0 1 ∧
        (1-f h)*Ax h+f h*Bx h=x (u h) ∧
        (1-f h)*Ay h+f h*By h=y (u h)) ∧
      HasDerivAt (fun h => (1-f h)*Az h+f h*Bz h-z (u h))
        ((1-q)*(avz-p*avy)+q*(bvz-p*bvy)) 0 ∧
      ∃ r > (0:ℝ), ∀ᶠ h in 𝓝 (0:ℝ), ∀ v g : ℝ,
        |v-j|<r → |g-q|<r →
        (1-g)*Ax h+g*Bx h=x v → (1-g)*Ay h+g*By h=y v →
        v=u h ∧ g=f h := by
  let origin : (ℝ × (ℝ × ℝ)) := (0,q,j)
  let fstC : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let fC : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let uC : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let F (w : (ℝ × (ℝ × ℝ))) := ((1-w.2.1)*Ax w.1+w.2.1*Bx w.1-x w.2.2,
    (1-w.2.1)*Ay w.1+w.2.1*By w.1-y w.2.2)
  let G (w : (ℝ × (ℝ × ℝ))) : (ℝ × (ℝ × ℝ)) := (w.1,F w)
  let dx : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (((1-q)*avx+q*bvx) • fstC+(b-o) • fC)-deriv x j • uC
  let dy : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ((1-q)*avy+q*bvy) • fstC-lj • uC
  let L : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) := fstC.prod (dx.prod dy)
  have X : HasStrictDerivAt x (deriv x j) j := cx.contDiffAt.hasStrictDerivAt_deriv (by norm_num)
  have Y : HasStrictDerivAt y (deriv y j) j := cy.contDiffAt.hasStrictDerivAt_deriv (by norm_num)
  have dfx : HasStrictFDerivAt (fun w : (ℝ × (ℝ × ℝ)) => (F w).1) dx origin := by
    have h := (((hasStrictFDerivAt_const (1:ℝ) origin).sub fC.hasStrictFDerivAt).mul
      (dAx.hasStrictFDerivAt.comp origin fstC.hasStrictFDerivAt)).add
      (fC.hasStrictFDerivAt.mul (dBx.hasStrictFDerivAt.comp origin fstC.hasStrictFDerivAt))
    have all := h.sub (X.hasStrictFDerivAt.comp origin uC.hasStrictFDerivAt)
    apply all.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp [dx,origin,a0,b0,fstC,fC,uC,ContinuousLinearMap.smulRight_apply]
    ring
  have dfy : HasStrictFDerivAt (fun w : (ℝ × (ℝ × ℝ)) => (F w).2) dy origin := by
    have h := (((hasStrictFDerivAt_const (1:ℝ) origin).sub fC.hasStrictFDerivAt).mul
      (dAy.hasStrictFDerivAt.comp origin fstC.hasStrictFDerivAt)).add
      (fC.hasStrictFDerivAt.mul (dBy.hasStrictFDerivAt.comp origin fstC.hasStrictFDerivAt))
    have all := h.sub (Y.hasStrictFDerivAt.comp origin uC.hasStrictFDerivAt)
    apply all.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp [dy,origin,ay0,by0,dyj,fstC,fC,uC,ContinuousLinearMap.smulRight_apply]
    ring
  have dG : HasStrictFDerivAt G L origin := fstC.hasStrictFDerivAt.prodMk (dfx.prodMk dfy)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have h0 : w.1=0 := congrArg Prod.fst hw
    have h1 : ((1-q)*avx+q*bvx)*w.1+(b-o)*w.2.1-deriv x j*w.2.2=0 := congrArg (fun v : (ℝ × (ℝ × ℝ)) => v.2.1) hw
    have h2 : ((1-q)*avy+q*bvy)*w.1-lj*w.2.2=0 := congrArg (fun v : (ℝ × (ℝ × ℝ)) => v.2.2) hw
    have hU : w.2.2=0 := (mul_eq_zero.mp (by simpa [h0] using! h2)).resolve_left nz
    have hF : w.2.1=0 := (mul_eq_zero.mp (by simpa [h0,hU] using! h1)).resolve_left gap
    exact Prod.ext h0 (Prod.ext hF hU)
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt G iso.toContinuousLinearMap origin := dG
  let e := strict.toOpenPartialHomeomorph G
  have ep : origin∈e.source := strict.mem_toOpenPartialHomeomorph_source
  have gp : G origin=(0,0) := by
    refine Prod.ext rfl ?_
    apply Prod.ext <;> simp [G,F,origin,a0,b0,ay0,by0,xj,yj,whereP]
  let u (h : ℝ) := (e.symm (h,0)).2.2
  let f (h : ℝ) := (e.symm (h,0)).2.1
  have inp : e.symm (0,0)=origin := by rw [←gp]; exact e.left_inv ep
  have u0 : u 0=j := congrArg (fun w : (ℝ × (ℝ × ℝ)) => w.2.2) inp
  have f0 : f 0=q := congrArg (fun w : (ℝ × (ℝ × ℝ)) => w.2.1) inp
  have dh : HasDerivAt (fun h : ℝ => (h,(0:ℝ × ℝ))) (1,0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ × ℝ))
  have inv : HasStrictFDerivAt e.symm iso.symm.toContinuousLinearMap (0,0) := by
    rw [←gp]; exact strict.to_localInverse
  have dInv := inv.hasFDerivAt.comp_hasDerivAt 0 dh
  have du : DifferentiableAt ℝ u 0 := dInv.differentiableAt.snd.snd
  have df : DifferentiableAt ℝ f 0 := dInv.differentiableAt.snd.fst
  have full : ∀ᶠ h in 𝓝 (0:ℝ), G (e.symm (h,0))=(h,0) := by
    have hm : (0,0)∈e.target := gp ▸ e.map_source ep
    filter_upwards [dh.continuousAt.eventually (e.open_target.mem_nhds hm)] with h hh
    exact e.right_inv hh
  have proj : ∀ᶠ h in 𝓝 (0:ℝ),
      (1-f h)*Ax h+f h*Bx h=x (u h) ∧ (1-f h)*Ay h+f h*By h=y (u h) := by
    filter_upwards [full] with h hh
    have e0 : (e.symm (h,0)).1=h := congrArg Prod.fst hh
    have e1 := congrArg (fun w : (ℝ × (ℝ × ℝ)) => w.2.1) hh
    have e2 := congrArg (fun w : (ℝ × (ℝ × ℝ)) => w.2.2) hh
    change (1-f h)*Ax ((e.symm (h,0)).1)+f h*Bx ((e.symm (h,0)).1)-x (u h)=0 at e1
    change (1-f h)*Ay ((e.symm (h,0)).1)+f h*By ((e.symm (h,0)).1)-y (u h)=0 at e2
    rw [e0] at e1 e2
    exact ⟨sub_eq_zero.mp e1,sub_eq_zero.mp e2⟩
  let H (h : ℝ) := (1-f h)*(Az h-p*Ay h)+f h*(Bz h-p*By h)-(z (u h)-p*y (u h))
  have dS : HasDerivAt (fun v => z v-p*y v) 0 (u 0) := by
    rw [u0]
    convert! ((cz.differentiable (by norm_num)).differentiableAt (x:=j)).hasDerivAt.sub
      (((cy.differentiable (by norm_num)).differentiableAt (x:=j)).hasDerivAt.const_mul p) using 1
    rw [dzj,dyj]; ring
  have dhH : HasDerivAt H ((1-q)*(avz-p*avy)+q*(bvz-p*bvy)) 0 := by
    have raw := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub df.hasDerivAt).mul
      (dAz.sub (dAy.hasDerivAt.const_mul p))).add
      (df.hasDerivAt.mul (dBz.sub (dBy.hasDerivAt.const_mul p)))
    convert! raw.sub (dS.comp 0 du.hasDerivAt) using 1
    simp [f0,az0,ay0,bz0,by0]
  have eqH : (fun h => (1-f h)*Az h+f h*Bz h-z (u h)) =ᶠ[𝓝 0] H := by
    filter_upwards [proj] with h hh
    dsimp [H]
    linear_combination p*hh.2
  refine ⟨u,f,u0,f0,du,df,?_,dhH.congr_of_eventuallyEq eqH,?_⟩
  · exact (df.continuousAt.eventually (isOpen_Ioo.mem_nhds (f0.symm ▸ fraction))).and proj
  · obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds ep)
    refine ⟨r,rp,?_⟩
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) rp] with h hh
    intro v g hv hg hx hy
    have ht : |h|<r := by simpa [Metric.mem_ball,Real.dist_eq] using! hh
    have inSource : (h,g,v)∈e.source := rs (by
      simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,origin,max_lt_iff] using!
        (show |h|<r ∧ |g-q|<r ∧ |v-j|<r from ⟨ht,hg,hv⟩))
    have imageEq : G (h,g,v)=(h,0) := by
      exact Prod.ext rfl (Prod.ext (sub_eq_zero.mpr hx) (sub_eq_zero.mpr hy))
    have invEq := e.left_inv inSource
    change e.symm (G (h,g,v))=(h,g,v) at invEq
    rw [imageEq] at invEq
    exact ⟨(congrArg (fun w : ℝ × (ℝ × ℝ) => w.2.2) invEq).symm,
      (congrArg (fun w : ℝ × (ℝ × ℝ) => w.2.1) invEq).symm⟩

private theorem comparison_coordinate_cut_velocities (f : ℝ → ℝ) (cf : ContDiff ℝ 1 f)
    {cuts : ℝ → Space} {t i p : ℝ} (c0 : cuts 0 = !₂[t,i,p])
    (dc : HasStrictDerivAt cuts 0 0) :
    HasStrictDerivAt (fun h => f (cuts h 0)) 0 0 ∧
    HasStrictDerivAt (fun h => f (cuts h 1-h)) (-deriv f i) 0 ∧
    HasStrictDerivAt (fun h => f (cuts h 1+h)) (deriv f i) 0 := by
  have P (j : Fin 3) : HasStrictDerivAt (fun h => cuts h j) 0 0 := by
    simpa using! (EuclideanSpace.proj (𝕜:=ℝ) j).hasStrictFDerivAt.comp_hasStrictDerivAt 0 dc
  have D (s : ℝ) : HasStrictDerivAt f (deriv f s) s := cf.contDiffAt.hasStrictDerivAt_deriv (by norm_num)
  have e : HasStrictDerivAt f (deriv f t) (cuts 0 0) := by simpa [c0] using! D t
  have m : HasStrictDerivAt f (deriv f i) (cuts 0 1-0) := by simpa [c0] using! D i
  have a : HasStrictDerivAt f (deriv f i) (cuts 0 1+0) := by simpa [c0] using! D i
  refine ⟨?_,?_,?_⟩
  · simpa using! e.scomp (h:=fun h : ℝ => cuts h 0) 0 (P 0)
  · simpa using! m.scomp (h:=fun h : ℝ => cuts h 1-h) 0 ((P 1).sub (hasStrictDerivAt_id (0:ℝ)))
  · simpa using! a.scomp (h:=fun h : ℝ => cuts h 1+h) 0 ((P 1).add (hasStrictDerivAt_id (0:ℝ)))

theorem left_private_projection_sign (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : 0<p) (hq : q∈Ioo 0 p) (linz : li≠0) (jn : lj≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v g : ℝ,
      |v-j|<r → |g-q/p|<r →
      g*x (cuts h 1-h)=x v → g*y (cuts h 1-h)=y v →
      0 < -li*(g*z (cuts h 1-h)-z v) := by
  have qf : q/p∈Ioo (0:ℝ) 1 := ⟨div_pos hq.1 hp,(div_lt_one hp).mpr hq.2⟩
  have xd := (comparison_coordinate_cut_velocities x cx c0 dc).2.1
  have yd := (comparison_coordinate_cut_velocities y cy c0 dc).2.1
  have zd := (comparison_coordinate_cut_velocities z cz c0 dc).2.1
  obtain ⟨u,f,u0,f0,_,_,_,der,r,rp,unique⟩ := projected_moving_chord_unique x y z
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun h => x (cuts h 1-h)) (fun h => y (cuts h 1-h)) (fun h => z (cuts h 1-h))
    qf (by simpa using! hp.ne') jn cx cy cz xj
    (by field_simp [hp.ne'] <;> ring) yj zj dyj dzj
    rfl rfl rfl (by simp [c0,xi]) (by simp [c0,yi]) (by simp [c0,zi])
    (hasStrictDerivAt_const 0 0) (hasStrictDerivAt_const 0 0) (hasDerivAt_const 0 0)
    xd yd zd.hasDerivAt
  have dH : HasDerivAt (fun h => f h*z (cuts h 1-h)-z (u h))
      (-(q/p*(p-q))*li) 0 := by
    convert! der using 1
    · simp
    · rw [dyi,dzi]; ring
  have positive := private_height_opposite_speed
    (mul_pos qf.1 (sub_pos.mpr hq.2)) linz
    (show f 0*z (cuts 0 1-0)-z (u 0)=0 by simp [c0,u0,zi,zj]) dH
  refine ⟨r,rp,?_⟩
  filter_upwards [positive,unique.filter_mono nhdsWithin_le_nhds] with h height unq
  intro v g hv hg hx hy
  obtain ⟨eqv,eqg⟩ := unq v g hv hg (by simpa using! hx) (by simpa using! hy)
  simpa [eqv,eqg] using! height

theorem right_private_projection_sign (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : p<1) (hq : q∈Ioo p 1) (linz : li≠0) (jn : lj≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v g : ℝ,
      |v-j|<r → |g-(q-p)/(1-p)|<r →
      (1-g)*x (cuts h 1+h)+g*x (cuts h 0)=x v →
      (1-g)*y (cuts h 1+h)+g*y (cuts h 0)=y v →
      0 < -li*((1-g)*z (cuts h 1+h)+g*z (cuts h 0)-z v) := by
  have den : 0<1-p := sub_pos.mpr hp
  have qf : (q-p)/(1-p)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hq.1) den,(div_lt_one den).mpr (by linarith [hq.2])⟩
  have xd := comparison_coordinate_cut_velocities x cx c0 dc
  have yd := comparison_coordinate_cut_velocities y cy c0 dc
  have zd := comparison_coordinate_cut_velocities z cz c0 dc
  obtain ⟨u,f,u0,f0,_,_,_,der,r,rp,unique⟩ := projected_moving_chord_unique x y z
    (fun h => x (cuts h 1+h)) (fun h => y (cuts h 1+h)) (fun h => z (cuts h 1+h))
    (fun h => x (cuts h 0)) (fun h => y (cuts h 0)) (fun h => z (cuts h 0))
    qf den.ne' jn cx cy cz xj (by field_simp [den.ne'] <;> ring) yj zj dyj dzj
    (by simp [c0,xi]) (by simp [c0,yi]) (by simp [c0,zi])
    (by simp [c0,xt]) (by simp [c0,yt]) (by simp [c0,zt])
    xd.2.2 yd.2.2 zd.2.2.hasDerivAt xd.1 yd.1 zd.1.hasDerivAt
  have dH : HasDerivAt
      (fun h => (1-f h)*z (cuts h 1+h)+f h*z (cuts h 0)-z (u h))
      (-((1-q)/(1-p)*(q-p))*li) 0 := by
    convert! der using 1
    rw [dyi,dzi]
    field_simp [den.ne'] <;> ring
  have cp : 0<(1-q)/(1-p)*(q-p) :=
    mul_pos (div_pos (sub_pos.mpr hq.2) den) (sub_pos.mpr hq.1)
  have positive := private_height_opposite_speed cp linz
    (show (1-f 0)*z (cuts 0 1+0)+f 0*z (cuts 0 0)-z (u 0)=0 by
      simp [c0,u0,zi,zt,zj]) dH
  refine ⟨r,rp,?_⟩
  filter_upwards [positive,unique.filter_mono nhdsWithin_le_nhds] with h height unq
  intro v g hv hg hx hy
  obtain ⟨eqv,eqg⟩ := unq v g hv hg hx hy
  simpa [eqv,eqg] using! height

end
end Trefoil.Nondevelopable
