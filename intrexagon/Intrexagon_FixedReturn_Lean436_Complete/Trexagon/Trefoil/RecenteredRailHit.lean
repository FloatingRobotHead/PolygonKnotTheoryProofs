import TrexagonCompat
import Trefoil.BoundaryBallCompression
import PhysicalFiberLinear
import Trefoil.SectionBProgress

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology
noncomputable section

private theorem opposite_sign_on_interval {f : ℝ → ℝ} (hf : Continuous f) {c r : ℝ}
    (only : ∀ z∈Icc (0:ℝ) 1, f z=r → z=c)
    (lo : f 0<r) (hi : r<f 1) {x y : ℝ} (hx : x∈Ico (0:ℝ) c) (hy : y∈Ioc c (1:ℝ)) :
    f x<r ∧ r<f y := by
  constructor
  · by_contra! h
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc hx.1 hf.continuousOn ⟨lo.le,h⟩
    exact (hz.2.trans_lt hx.2).ne (only z ⟨hz.1,(hz.2.trans hx.2.le).trans (hy.1.le.trans hy.2)⟩ eq)
  · by_contra! h
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc hy.2 hf.continuousOn ⟨h,hi.le⟩
    exact (hy.1.trans_le hz.1).ne (only z ⟨((hx.1.trans hx.2.le).trans hy.1.le).trans hz.1,hz.2⟩ eq).symm

private theorem outward_offset {f : ℝ → ℝ} (hf : Continuous f) {c r d : ℝ}
    (only : ∀ z∈Icc (0:ℝ) 1, f z=r → z=c)
    (ord : (f 0<r ∧ r<f 1) ∨ (r<f 0 ∧ f 1<r)) (dp : 0<d) (left : d<c) (right : d<1-c) :
    ∃ s∈Ioo (0:ℝ) 1, r<f s ∧ |s-c|=d ∧ ∀ z, (r<f z ∧ |z-c|=d) ↔ z=s := by
  have opts (z : ℝ) : |z-c|=d ↔ z=c-d ∨ z=c+d := by
    rw [abs_eq dp.le]
    constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
  have lc : c-d∈Ico (0:ℝ) c := ⟨by linarith,by linarith⟩
  have rc : c+d∈Ioc c (1:ℝ) := ⟨by linarith,by linarith⟩
  rcases ord with h|h
  · have p := opposite_sign_on_interval hf only h.1 h.2 lc rc
    refine ⟨c+d,⟨by linarith,by linarith⟩,p.2,(opts _).mpr (.inr rfl),fun z => ⟨?_,?_⟩⟩
    · rintro ⟨hz,abs⟩
      exact ((opts z).mp abs).resolve_left (fun e => (not_lt_of_ge p.1.le) (e ▸ hz))
    · rintro rfl
      exact ⟨p.2,(opts _).mpr (.inr rfl)⟩
  · have p := opposite_sign_on_interval hf.neg (r := -r) (fun z hz eq => only z hz (neg_injective eq))
      (neg_lt_neg h.1) (neg_lt_neg h.2) lc rc
    have leftOut : r<f (c-d) := neg_lt_neg_iff.mp p.1
    have rightIn : f (c+d)<r := neg_lt_neg_iff.mp p.2
    refine ⟨c-d,⟨by linarith,by linarith⟩,leftOut,(opts _).mpr (.inl rfl),fun z => ⟨?_,?_⟩⟩
    · rintro ⟨hz,abs⟩
      exact ((opts z).mp abs).resolve_right (fun e => (not_lt_of_ge rightIn.le) (e ▸ hz))
    · rintro rfl
      exact ⟨leftOut,(opts _).mpr (.inl rfl)⟩

private theorem packed_axis_norm (z : ℝ) : ‖Planar.pack z 0‖=|z| := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs,Real.norm_eq_abs]

private theorem outer_shell (F : (ℝ × ℂ) ≃ₜ Space) {r c β : ℝ} (bp : 0<β)
    (only : ∀ z∈Icc (0:ℝ) 1, ‖F (z,0)‖=r → z=c)
    {T : Set Space} (compact : IsCompact T) (out : ∀ x∈T, r<‖x‖) :
    ∃ R>r, (∀ x∈T, R<‖x‖) ∧ ∀ z∈Icc (0:ℝ) 1, r≤‖F (z,0)‖ →
      β≤dist (F (z,0)) (F (c,0)) → R<‖F (z,0)‖ := by
  let f (z : ℝ) := F (z,0)
  have cf : Continuous f := F.continuous.comp (continuous_id.prodMk continuous_const)
  let K := (f '' Icc (0:ℝ) 1 ∩ {x | r≤‖x‖}) ∩ (ball (f c) β)ᶜ
  have kc : IsCompact K := ((isCompact_Icc.image cf).inter_right
    (isClosed_le continuous_const continuous_norm)).inter_right isOpen_ball.isClosed_compl
  have above (x) (hx : x∈T∪K) : r<‖x‖ := by
    rcases hx with t | ⟨⟨⟨z,hz,rfl⟩,le⟩,far⟩
    · exact out x t
    · apply lt_of_le_of_ne le
      intro eq
      exact far ((only z hz eq.symm) ▸ mem_ball_self bp)
  let vals := (fun x : Space => ‖x‖) '' (T∪K)
  have missing : r∉vals := by
    rintro ⟨x,hx,eq⟩
    exact (above _ hx).ne eq.symm
  obtain ⟨h,hp,avoid⟩ := Metric.mem_nhds_iff.mp
    (((compact.union kc).image continuous_norm).isClosed.isOpen_compl.mem_nhds missing)
  have margin (x) (hx : x∈T∪K) : r+h/2<‖x‖ := by
    have sep : ¬dist ‖x‖ r<h := fun inBall => avoid inBall (mem_image_of_mem _ hx)
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (above _ hx))] at sep
    linarith
  exact ⟨r+h/2,by linarith,fun x hx => margin _ (.inl hx),
    fun z hz le far => margin _ (.inr ⟨⟨⟨z,hz,rfl⟩,le⟩,not_lt_of_ge far⟩)⟩

set_option maxHeartbeats 1600000 in

theorem transverse_rail_of_topological_hit (D : (ℝ × ℂ) ≃ₜ Space) (W : Space ≃ₜ Space)
    {A T : Set Space} (ct : IsCompact T) {c r : ℝ} (hc : c∈Ioo (0:ℝ) 1)
    (hits : ∀ z∈Icc (0:ℝ) 1, ‖W (D (z,0))‖=r ↔ z=c)
    (order : (‖W (D (0,0))‖<r ∧ r<‖W (D (1,0))‖) ∨ (r<‖W (D (0,0))‖ ∧ ‖W (D (1,0))‖<r))
    (inside : ∀ x∈A, ‖W x‖<r) (outside : ∀ x∈T, r<‖W x‖) :
    ∃ (V : Space ≃ₜ Space) (d s : ℝ) (L : (ℝ × ℂ) →L[ℝ] ℝ),
      0<d ∧ s∈Ioo (0:ℝ) 1 ∧ (∀ x∈A, ‖V x‖<d) ∧ (∀ x∈T, d<‖V x‖) ∧
      (∀ z∈Icc (0:ℝ) 1, ‖V (D (z,0))‖=d ↔ z=s) ∧
      HasStrictFDerivAt (fun p => ‖V (D p)‖) L (s,0) ∧ L (1,0)≠0 := by
  let F := D.trans W
  let b := F (c,0)
  have mark : ‖b‖=r := (hits c (Ioo_subset_Icc_self hc)).mpr rfl
  let E := D.symm.trans ((Homeomorph.subRight ((c,0) : ℝ × ℂ)).trans packLinear.toHomeomorph)
  have coords (p : ℝ × ℂ) : E (D p)=Planar.pack (p.1-c) p.2 := by simp [E]
  have at0 : E (D (c,0))=0 := by rw [coords]; ext i; fin_cases i <;> simp
  have misses : (0 : Space)∉E '' T := by
    rintro ⟨x,hx,eq⟩
    have same := E.injective (eq.trans at0.symm)
    exact (outside x hx).ne (same ▸ mark.symm)
  obtain ⟨δ,δp,off⟩ := Metric.mem_nhds_iff.mp ((ct.image E.continuous).isClosed.isOpen_compl.mem_nhds misses)
  let d := min δ (min c (1-c))/2
  have dp : 0<d := half_pos (lt_min δp (lt_min hc.1 (sub_pos.mpr hc.2)))
  have lim : d<min δ (min c (1-c)) := half_lt_self (lt_min δp (lt_min hc.1 (sub_pos.mpr hc.2)))
  obtain ⟨dδ,dc,dtop⟩ := (lt_min_iff.mp lim).imp_right lt_min_iff.mp
  let B := W.symm.trans E
  have zero : B b=0 := by simpa [B,b,F] using! at0
  have m : B ⁻¹' ball 0 d∈𝓝 b := B.continuous.continuousAt (isOpen_ball.mem_nhds (zero ▸ mem_ball_self dp))
  obtain ⟨β,bp,near⟩ := Metric.mem_nhds_iff.mp m
  have only (z) (hz : z∈Icc (0:ℝ) 1) := (hits z hz).mp
  obtain ⟨R,gap,out,far⟩ := outer_shell F bp only (ct.image W.continuous)
    (fun _ ⟨x,hx,e⟩ => e ▸ outside x hx)
  obtain ⟨G,tiny,fix,closer⟩ := SplitBand.shrink_ball_to_mark mark gap bp
  let V := W.trans (G.trans B)
  have round (x : Space) (h : R≤‖W x‖) : V x=E x := by
    change E (W.symm (G (W x)))=_
    rw [fix _ h,W.symm_apply_apply]
  have radial (z : ℝ) : ‖E (D (z,0))‖=|z-c| := by rw [coords,packed_axis_norm]
  let f (z : ℝ) := ‖F (z,0)‖
  have cf : Continuous f := (F.continuous.comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨s,hs,sOut,distS,unique⟩ := outward_offset cf only order dp dc dtop
  have thin (y : Space) (h : dist y b<β) : ‖B y‖<d := mem_ball_zero_iff.mp (near h)
  have freeze (z : ℝ) (hz : z∈Icc (0:ℝ) 1) (outz : r≤f z) (away : d≤|z-c|) : R<f z := by
    apply far z hz outz
    apply le_of_not_gt
    intro shortDist
    have small := thin _ shortDist
    change ‖E (W.symm (W (D (z,0))))‖<d at small
    rw [W.symm_apply_apply,radial] at small
    exact (not_lt_of_ge away) small
  have localRound : ∀ᶠ p in 𝓝 ((s,0) : ℝ × ℂ), V (D p)=Planar.pack (p.1-c) p.2 := by
    have g := (F.continuous.norm.continuousAt (x:=(s,0))).eventually_const_lt
      (freeze s (Ioo_subset_Icc_self hs) sOut.le distS.ge)
    exact g.mono (fun p hp => (round _ hp.le).trans (coords _))
  have smooth : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => ‖Planar.pack (p.1-c) p.2‖) (s,0) := by
    have nz : Planar.pack (s-c) 0≠0 := norm_pos_iff.mp (packed_axis_norm _ ▸ distS ▸ dp)
    have vec : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => Planar.pack (p.1-c) p.2) (s,0) :=
      packLinear.contDiff.contDiffAt.comp _ ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
    exact (contDiffAt_norm ℝ (n:=1) nz).comp (s,0) vec
  obtain ⟨L,hL⟩ : ∃ L, HasStrictFDerivAt (fun p : ℝ × ℂ => ‖V (D p)‖) L (s,0) :=
    ⟨_,(smooth.hasStrictFDerivAt_fderiv (by norm_num)).congr_of_eventuallyEq (localRound.mono (fun _ eq => congrArg norm eq.symm))⟩
  refine ⟨V,d,s,L,dp,hs,fun x hx => thin _ (tiny _ (inside x hx).le),?_,?_,hL,?_⟩
  · intro x hx
    rw [round x (out _ (mem_image_of_mem _ hx)).le]
    exact dδ.trans_le (le_of_not_gt (fun h => off (mem_ball_zero_iff.mpr h) (mem_image_of_mem _ hx)))
  · intro z hz
    constructor
    · intro eq
      have exterior : r<f z := lt_of_not_ge (fun h => (thin _ (tiny _ h)).ne eq)
      have away : β≤dist (F (z,0)) b := le_of_not_gt (fun close =>
        (thin _ ((closer _).trans_lt close)).ne eq)
      have unchanged := congrArg norm (round (D (z,0)) (far z hz exterior.le away).le)
      exact (unique z).mp ⟨exterior,(radial z).symm.trans (unchanged.symm.trans eq)⟩
    · intro same
      subst z
      exact (congrArg norm (round (D (s,0)) (freeze s hz sOut.le distS.ge).le)).trans ((radial s).trans distS)
  · have along : HasDerivAt (fun z : ℝ => (z,(0:ℂ))) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
    have derivation := hL.hasFDerivAt.comp_hasDerivAt s along
    have agree : (fun z : ℝ => ‖V (D (z,0))‖) =ᶠ[𝓝 s] (fun z => |z-c|) :=
      ((continuous_id.prodMk (continuous_const (y:=(0:ℂ)))).continuousAt.eventually localRound).mono
        (fun z eq => (congrArg norm eq).trans (packed_axis_norm _))
    have straight := derivation.congr_of_eventuallyEq agree.symm
    have nonzero : s-c≠0 := abs_pos.mp (distS ▸ dp)
    rcases lt_or_gt_of_ne nonzero with neg|pos
    · have around := (continuous_id.sub (continuous_const (y:=c))).continuousAt.eventually_lt_const neg
      have line := straight.congr_of_eventuallyEq (around.mono (fun z h => (abs_of_neg h).symm))
      have unit := ((hasDerivAt_id s).sub_const c).neg
      have h : L (1,0)= -1 := line.unique unit
      simp [h]
    · have around := (continuous_id.sub (continuous_const (y:=c))).continuousAt.eventually_const_lt pos
      have line := straight.congr_of_eventuallyEq (around.mono (fun z h => (abs_of_pos h).symm))
      have h : L (1,0)=1 := line.unique ((hasDerivAt_id s).sub_const c)
      simp [h]

end
end Trefoil.Tangle.BandTrim
