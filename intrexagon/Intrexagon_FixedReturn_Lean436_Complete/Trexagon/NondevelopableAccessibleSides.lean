import TrexagonCompat
import CrossedCutsFirstOrder
import RulingSubchordSides

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem projected_moving_chord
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
        ((1-q)*(avz-p*avy)+q*(bvz-p*bvy)) 0 := by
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
  refine ⟨u,f,u0,f0,du,df,?_,dhH.congr_of_eventuallyEq eqH⟩
  exact (df.continuousAt.eventually (isOpen_Ioo.mem_nhds (f0.symm ▸ fraction))).and proj

private theorem coordinate_cut_velocities (f : ℝ → ℝ) (cf : ContDiff ℝ 1 f)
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

theorem left_private_return_height (x y z : ℝ → ℝ) {cuts : ℝ → Space} {t i j p q li lj : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : 0<p) (hq : q∈Ioo 0 p) (jn : lj≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ u f : ℝ → ℝ, u 0=j ∧ f 0=q/p ∧ DifferentiableAt ℝ u 0 ∧
      DifferentiableAt ℝ f 0 ∧
      (∀ᶠ h in 𝓝 0, f h∈Ioo 0 1 ∧
        f h*x (cuts h 1-h)=x (u h) ∧ f h*y (cuts h 1-h)=y (u h)) ∧
      HasDerivAt (fun h => f h*z (cuts h 1-h)-z (u h)) (-(q/p)*li*(p-q)) 0 := by
  have qf : q/p∈Ioo (0:ℝ) 1 := ⟨div_pos hq.1 hp,(div_lt_one hp).mpr hq.2⟩
  have xd := (coordinate_cut_velocities x cx c0 dc).2.1
  have yd := (coordinate_cut_velocities y cy c0 dc).2.1
  have zd := (coordinate_cut_velocities z cz c0 dc).2.1
  obtain ⟨u,f,u0,f0,du,df,pr,der⟩ := projected_moving_chord x y z
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun h => x (cuts h 1-h)) (fun h => y (cuts h 1-h)) (fun h => z (cuts h 1-h))
    qf (by simpa using! hp.ne') jn cx cy cz xj
    (by field_simp [hp.ne'] <;> ring) yj zj dyj dzj
    rfl rfl rfl (by simp [c0,xi]) (by simp [c0,yi]) (by simp [c0,zi])
    (hasStrictDerivAt_const 0 0) (hasStrictDerivAt_const 0 0) (hasDerivAt_const 0 0)
    xd yd zd.hasDerivAt
  refine ⟨u,f,u0,f0,du,df,by simpa using! pr,?_⟩
  convert! der using 1
  · simp
  · rw [dyi,dzi]; ring

theorem right_private_return_height (x y z : ℝ → ℝ) {cuts : ℝ → Space} {t i j p q li lj : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : p<1) (hq : q∈Ioo p 1) (jn : lj≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ u f : ℝ → ℝ, u 0=j ∧ f 0=(q-p)/(1-p) ∧ DifferentiableAt ℝ u 0 ∧
      DifferentiableAt ℝ f 0 ∧
      (∀ᶠ h in 𝓝 0, f h∈Ioo 0 1 ∧
        (1-f h)*x (cuts h 1+h)+f h*x (cuts h 0)=x (u h) ∧
        (1-f h)*y (cuts h 1+h)+f h*y (cuts h 0)=y (u h)) ∧
      HasDerivAt (fun h => (1-f h)*z (cuts h 1+h)+f h*z (cuts h 0)-z (u h))
        (((1-q)/(1-p))*li*(p-q)) 0 := by
  have den : 0<1-p := sub_pos.mpr hp
  have qf : (q-p)/(1-p)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hq.1) den,(div_lt_one den).mpr (by linarith [hq.2])⟩
  have xd := coordinate_cut_velocities x cx c0 dc
  have yd := coordinate_cut_velocities y cy c0 dc
  have zd := coordinate_cut_velocities z cz c0 dc
  obtain ⟨u,f,u0,f0,du,df,pr,der⟩ := projected_moving_chord x y z
    (fun h => x (cuts h 1+h)) (fun h => y (cuts h 1+h)) (fun h => z (cuts h 1+h))
    (fun h => x (cuts h 0)) (fun h => y (cuts h 0)) (fun h => z (cuts h 0))
    qf den.ne' jn cx cy cz xj (by field_simp [den.ne'] <;> ring) yj zj dyj dzj
    (by simp [c0,xi]) (by simp [c0,yi]) (by simp [c0,zi])
    (by simp [c0,xt]) (by simp [c0,yt]) (by simp [c0,zt])
    xd.2.2 yd.2.2 zd.2.2.hasDerivAt xd.1 yd.1 zd.1.hasDerivAt
  refine ⟨u,f,u0,f0,du,df,pr,?_⟩
  convert! der using 1
  rw [dyi,dzi]
  field_simp [den.ne'] <;> ring
theorem private_height_opposite_speed {H : ℝ → ℝ} {c li : ℝ}
    (cp : 0<c) (nz : li≠0) (atZero : H 0=0)
    (der : HasDerivAt H (-c*li) 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < -li*H h := by
  have d : HasDerivAt (fun h => -li*H h) (c*li^2) 0 := by
    convert! der.const_mul (-li) using 1 <;> ring
  have lim := hasDerivAt_iff_tendsto_slope.mp d
  have positive : 0<c*li^2 := mul_pos cp (sq_pos_of_ne_zero nz)
  filter_upwards [(lim.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    ((isOpen_Ioi (a := (0:ℝ))).mem_nhds positive),self_mem_nhdsWithin] with h hs hp
  have hp' : 0<h := hp
  simp only [slope,vsub_eq_sub,sub_zero,smul_eq_mul,atZero,mul_zero] at hs
  have good := mul_pos hp' hs
  rwa [←mul_assoc,mul_inv_cancel₀ hp'.ne',one_mul] at good

theorem accessible_bit_of_height {H li ld : ℝ} (opposite : 0 < -li*H) (dn : ld≠0) :
    (0<ld*H ↔ li*ld<0) := by
  have negative : li*H<0 := by nlinarith only [opposite]
  rcases mul_neg_iff.mp negative with ⟨lp,hn⟩|⟨ln,hp⟩ <;>
    rcases lt_or_gt_of_ne dn with dneg|dpos
  · exact iff_of_true (mul_pos_of_neg_of_neg dneg hn) (mul_neg_of_pos_of_neg lp dneg)
  · exact iff_of_false (not_lt_of_ge (mul_neg_of_pos_of_neg dpos hn).le)
      (not_lt_of_ge (mul_pos lp dpos).le)
  · exact iff_of_false (not_lt_of_ge (mul_neg_of_neg_of_pos dneg hp).le)
      (not_lt_of_ge (mul_pos_of_neg_of_neg ln dneg).le)
  · exact iff_of_true (mul_pos dpos hp) (mul_neg_of_neg_of_pos ln dpos)

theorem left_return_accessible_bit {H : ℝ → ℝ} {p q li ld : ℝ}
    (hp : 0<p) (hq : q∈Ioo 0 p) (ln : li≠0) (dn : ld≠0) (zero : H 0=0)
    (der : HasDerivAt H (-(q/p)*li*(p-q)) 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (0<ld*H h ↔ li*ld<0) := by
  have cp : 0<(q/p)*(p-q) := mul_pos (div_pos hq.1 hp) (sub_pos.mpr hq.2)
  have d : HasDerivAt H (-((q/p)*(p-q))*li) 0 := by convert! der using 1; ring
  exact (private_height_opposite_speed cp ln zero d).mono fun _ h => accessible_bit_of_height h dn

theorem right_return_accessible_bit {H : ℝ → ℝ} {p q li ld : ℝ}
    (hp : p<1) (hq : q∈Ioo p 1) (ln : li≠0) (dn : ld≠0) (zero : H 0=0)
    (der : HasDerivAt H (((1-q)/(1-p))*li*(p-q)) 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (0<ld*H h ↔ li*ld<0) := by
  have cp : 0<((1-q)/(1-p))*(q-p) :=
    mul_pos (div_pos (sub_pos.mpr hq.2) (sub_pos.mpr hp)) (sub_pos.mpr hq.1)
  have d : HasDerivAt H (-(((1-q)/(1-p))*(q-p))*li) 0 := by convert! der using 1; ring
  exact (private_height_opposite_speed cp ln zero d).mono fun _ h => accessible_bit_of_height h dn

end
end Trefoil.Nondevelopable
