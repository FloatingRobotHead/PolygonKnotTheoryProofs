import TrexagonCompat
import Trefoil.CommonRailShell
import Trefoil.CrossingBandShell

namespace Trefoil.Tangle
open Set Metric SplitBand
open scoped Topology
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc
open private disk_action_motion from Trefoil.BandTwistLocalization
open private strand_in_disk nonvanishing_strand from CrossingBands

noncomputable def boundaryRail (k : ℝ) (e : Bool) (z : Time) :=
  chordBand k (z,if e then 1 else 0)

noncomputable def railClosure (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ)) (k : ℝ) : Set Space :=
  D '' O ∪ ⋃ e : Bool, range (fun z : Time => D (boundaryRail k e z))

private theorem shrink_crossing_disks {k : ℝ} (nk : k≠0) (small : |k|<1/4)
    (w : C(ℝ,ℝ)) (width : ∀ s, w s∈Ioc (0:ℝ) 1)
    (ends : ∀ s, s≤0 ∨ 1≤s → w s=1) :
    ∃ A : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Continuous (fun p : Time × (ℝ × ℂ) => A p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℂ) => (A p.1).symm p.2) ∧ (∀ x, A 0 x=x) ∧
      (∀ t s x, s≤0 ∨ 1≤s ∨ 1≤‖x‖ → A t (s,x)=(s,x)) ∧
      ∀ (z : Time) (x : ℂ), ‖x‖≤‖crossingStrand k z‖ → A 1 (z.val,x)=(z.val,(w z.val:ℂ)*x) := by
  let rad : C(ℝ,ℝ) := ⟨fun s => ‖fullStrand k s‖,(fullStrand k).continuous.norm⟩
  have b (s : ℝ) : rad s∈Ioo (0:ℝ) 1 :=
    ⟨norm_pos_iff.mpr (nonvanishing_strand nk _),strand_in_disk small _⟩
  obtain ⟨A,cf,ci,start,fix,act⟩ := disk_action_motion rad (w*rad) 0 b
    (fun s => ⟨mul_pos (width s).1 (b s).1, (mul_le_of_le_one_left (b s).1.le (width s).2).trans_lt (b s).2⟩)
  refine ⟨A,cf,ci,start,?_,?_⟩
  · intro t s x out
    apply fix
    rcases out with low|high|far
    · exact Or.inr ⟨by simp [ends _ (.inl low)],rfl⟩
    · exact Or.inr ⟨by simp [ends _ (.inr high)],rfl⟩
    · exact Or.inl far
  · intro z x hx
    have eq : rad z.val=‖crossingStrand k z‖ := by simp [rad,fullStrand,projIcc_val]
    rw [act _ _ (eq ▸ hx)]
    simp [(b z.val).1.ne']

theorem isotopic_crossing_of_local_spherical_product
    (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ)) {k m l h a η : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1})
    (lp : 0<l) (lh : l<h) (h1 : h<1) (ap : 0<a) (ep : 0<η)
    (levels : ∀ s∈Icc l h, ∀ x : ℂ, ‖x‖≤η → ‖D (s,x)‖=a+(s-l))
    (remote : ∀ z u : Time, z.val≤l ∨ h≤z.val →
      ‖D (chordBand k (z,u))‖≤a ∨ a+(h-l)≤‖D (chordBand k (z,u))‖)
    (outside : ∀ p∈O, (p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) ∧
      (‖D p‖≤a ∨ a+(h-l)≤‖D p‖)) :
    AmbientIsotopic (railClosure D O k) (railClosure D O m) := by
  let d := min 1 η
  have dp : 0<d := lt_min one_pos ep
  have d1 : d≤1 := min_le_left ..
  have de : d≤η := min_le_right ..
  have dis : Disjoint (Ioo (0:ℝ) 1)ᶜ (Icc l h) :=
    Set.disjoint_left.mpr (fun _ out s => out ⟨lp.trans_le s.1,s.2.trans_lt h1⟩)
  obtain ⟨v,v₀,v₁,vr⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl isClosed_Icc dis
  let w : C(ℝ,ℝ) := ⟨fun s => 1-v s+v s*d,by fun_prop⟩
  have bound (s : ℝ) : w s∈Ioc (0:ℝ) 1 := by
    have b := convex_Icc d 1 (right_mem_Icc.mpr d1) (left_mem_Icc.mpr d1)
      (sub_nonneg.mpr (vr s).2) (vr s).1 (sub_add_cancel 1 (v s))
    simpa [w] using! And.intro (dp.trans_le b.1) b.2
  have on {s : ℝ} (inWin : s∈Icc l h) : w s=d := by simp [w,v₁ inWin]
  obtain ⟨A,ca,ia,az,af,scale⟩ := shrink_crossing_disks nk sk w bound (fun s out => by
    have n : s∉Ioo (0:ℝ) 1 := fun mem => out.elim (fun e => not_lt_of_ge e mem.1) (fun e => not_lt_of_ge e mem.2)
    simp [w,v₀ n])
  obtain ⟨B,cb,ib,bz,bf,rot,unchanged⟩ := localize_actual_band_twist sk sm lo hi lp lh h1
  let b := a+(h-l)
  have ab : a<b := by dsimp [b]; linarith
  have top (r : Icc a b) : r.val≤a+(h-l) := r.property.2
  let time (r : Icc a b) : Time := ⟨l+(r.val-a),by linarith [r.property.1], by linarith [top r]⟩
  have ct : Continuous time := by apply Continuous.subtype_mk; fun_prop
  have inWin (r : Icc a b) : (time r).val∈Icc l h :=
    ⟨by dsimp [time]; linarith [r.property.1],by change l+(r.val-a)≤h; linarith [top r]⟩
  let strand (z : Time) := crossingStrand k z
  let angle (z : Time) := Complex.exp ((turnAngle l h z.val:ℂ)*Complex.I)
  have ca' : Continuous angle := by dsimp [angle,turnAngle]; fun_prop
  have unit (z : Time) : ‖angle z‖=1 := Complex.norm_exp_ofReal_mul_I _
  let n : C(Icc a b,Space) := ⟨fun r => D ((time r).val,0),by fun_prop⟩
  let f : C(Icc a b,Space) := ⟨fun r => D ((time r).val,(d:ℂ)*strand (time r)),by
    dsimp [strand]; fun_prop⟩
  let g : C(Icc a b,Space) := ⟨fun r => D ((time r).val,(d:ℂ)*(angle (time r)*strand (time r))),by
    dsimp [strand]; fun_prop⟩
  have ds (z : Time) : ‖(d:ℂ)*strand z‖≤η := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg dp.le]
    exact (mul_le_of_le_one_right dp.le (strand_in_disk sk z).le).trans de
  have size (r : Icc a b) (x : ℂ) (hx : ‖x‖≤η) : ‖D ((time r).val,x)‖=r.val := by
    rw [levels _ (inWin r) _ hx]; change a+(l+(r.val-a)-l)=r.val; ring
  have ends (z : Time) (out : z.val≤l ∨ h≤z.val) : angle z=1 := by
    rcases out with low|high
    · simp [angle,turnAngle_before lh low]
    · simp [angle,turnAngle_after lh high,Complex.exp_two_pi_mul_I]
  have dn : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr dp.ne'
  obtain ⟨J,cj,ij,jz,jf,move⟩ := common_rail_shell_motion ap ab n f g
    (fun r => ⟨size r 0 (by simpa using! ep.le),size r _ (ds _),size r _ (by
      simpa only [norm_mul,unit,one_mul] using! ds (time r))⟩)
    (fun r => ⟨fun eq => (mul_ne_zero dn (nonvanishing_strand nk _)) (congrArg Prod.snd (D.injective eq)),
      fun eq => (mul_ne_zero dn (mul_ne_zero (Complex.exp_ne_zero _) (nonvanishing_strand nk _)))
        (congrArg Prod.snd (D.injective eq))⟩)
    (fun r side => by
      have cut : (time r).val≤l ∨ h≤(time r).val := by
        rcases side with left|right
        · left; change l+(r.val-a)≤l; rw [left]; linarith
        · right; change h≤l+(r.val-a); rw [right]; dsimp [b]; linarith
      simp [f,g,ends _ cut])
  let side (e : Bool) : Time := if e then 1 else 0
  have inside (z u : Time) : ‖(chordBand k (z,u)).2‖≤‖strand z‖ := by
    change ‖(u.val:ℂ)*strand z‖≤‖strand z‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) u.property.2
  have fits (z u : Time) : A 1 (chordBand k (z,u))=(z.val,(w z.val:ℂ)*(chordBand k (z,u)).2) :=
    scale _ _ (inside z u)
  have twist (z u : Time) : A 1 (B 1 (chordBand m (z,u)))=
      (z.val,(w z.val:ℂ)*(angle z*(chordBand k (z,u)).2)) := by
    rw [rot]; exact scale _ _ (by rw [norm_mul,unit,one_mul]; exact inside z u)
  have send (z : Time) (e : Bool) :
      J 1 (D (A 1 (boundaryRail k e z)))=D (A 1 (B 1 (boundaryRail m e z))) := by
    change J 1 (D (A 1 (chordBand k (z,side e))))=D (A 1 (B 1 (chordBand m (z,side e))))
    by_cases hwin : z.val∈Icc l h
    · let r : Icc a b := ⟨a+(z.val-l),by linarith [hwin.1],by dsimp [b]; linarith [hwin.2]⟩
      have same : time r=z := Subtype.ext (by change l+(a+(z.val-l)-a)=z.val; ring)
      rw [fits,twist,on hwin]
      cases e
      · simpa [n,same,side,chordBand] using! (move r).1
      · simpa [f,g,same,side,chordBand,strand] using! (move r).2
    · have out : z.val≤l ∨ h≤z.val := by
        by_cases left : z.val≤l
        · exact Or.inl left
        · exact Or.inr (le_of_not_ge (fun q => hwin ⟨le_of_not_ge left,q⟩))
      rw [unchanged _ _ out]
      apply jf
      let u := side e
      let v : Time := ⟨w z.val*u.val,mul_nonneg (bound _).1.le u.property.1,
        mul_le_one₀ (bound _).2 u.property.1 u.property.2⟩
      have material : A 1 (chordBand k (z,u))=chordBand k (z,v) := by
        rw [fits]; refine Prod.ext rfl ?_; simp [chordBand,v,mul_assoc]
      exact material ▸ remote z v out
  let L (t : Time) := (D.symm.trans (A t)).trans D
  let R (t : Time) := (D.symm.trans ((B t).trans (A t))).trans D
  let H (t : Time) := ((L t).trans (J t)).trans (R t).symm
  have cL : Continuous (fun p : Time × Space => L p.1 p.2) :=
    D.continuous.comp (ca.comp (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd)))
  have iL : Continuous (fun p : Time × Space => (L p.1).symm p.2) :=
    D.continuous.comp (ia.comp (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd)))
  have cR : Continuous (fun p : Time × Space => R p.1 p.2) :=
    D.continuous.comp (ca.comp (continuous_fst.prodMk (cb.comp
      (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd)))))
  have iR : Continuous (fun p : Time × Space => (R p.1).symm p.2) :=
    D.continuous.comp (ib.comp (continuous_fst.prodMk (ia.comp
      (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd)))))
  have action {x y} (eq : J 1 (L 1 x)=R 1 y) : H 1 x=y := (R 1).symm_apply_eq.mpr eq
  have rest : H 1 '' (D '' O)=D '' O := by
    refine (image_congr (g:=id) ?_).trans (image_id _)
    rintro _ ⟨p,hp,rfl⟩
    apply action
    change J 1 (D (A 1 (D.symm (D p))))=D (A 1 (B 1 (D.symm (D p))))
    rw [D.symm_apply_apply,af 1 p.1 p.2 (outside p hp).1,bf 1 p.1 p.2 (outside p hp).1,
      af 1 p.1 p.2 (outside p hp).1,jf _ (outside p hp).2]
  refine ⟨H,iR.comp (continuous_fst.prodMk (cj.comp (continuous_fst.prodMk cL))),
    iL.comp (continuous_fst.prodMk (ij.comp (continuous_fst.prodMk cR))),?_,?_⟩
  · intro x; apply (R 0).symm_apply_eq.mpr
    change J 0 (D (A 0 (D.symm x)))=D (A 0 (B 0 (D.symm x)))
    rw [jz,bz]
  · change H 1 '' railClosure D O k=railClosure D O m
    unfold railClosure
    rw [image_union,rest,image_iUnion]
    congr 1; apply iUnion_congr; intro e
    rw [←range_comp]
    apply congrArg range
    funext z; apply action
    simpa [L,R] using! send z e

end
end Trefoil.Tangle
