import TrexagonCompat
import Trefoil.RegularizeSpanningSphere

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

private theorem signs_at_unique_hit {f : ℝ → ℝ} (cont : Continuous f) {c r : ℝ}
    (ends : f 0<r ∧ r<f 1) (only : ∀ z∈Icc (0:ℝ) 1, f z=r → z=c)
    {z : ℝ} (hz : z∈Icc (0:ℝ) 1) : (z<c → f z<r) ∧ (c<z → r<f z) := by
  constructor
  · intro less; by_contra! ge
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hz.1 cont.continuousOn ⟨ends.1.le,ge⟩
    have xc := only x ⟨hx.1,hx.2.trans hz.2⟩ eq
    exact (not_le_of_gt less) (xc ▸ hx.2)
  · intro greater; by_contra! le
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hz.2 cont.continuousOn ⟨le,ends.2.le⟩
    have xc := only x ⟨hz.1.trans hx.1,hx.2⟩ eq
    exact (not_le_of_gt greater) (xc ▸ hx.1)

theorem increasing_tilt_preserves_level (f : ℝ × ℂ → ℝ) (cf : Continuous f) {c r : ℝ}
    (root : f (c,0)=r) (ends : f (0,0)<r ∧ r<f (1,0))
    (only : ∀ z∈Icc (0:ℝ) 1, f (z,0)=r → z=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt f L (c,0))
    (v : ℂ) (pos : 0<L (0,v)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z∈Icc (0:ℝ) 1,
      f (z,(h*(z-c)) • v)=r ↔ z=c := by
  classical
  let F (p : ℝ × ℝ) : ℝ × ℂ := (p.1,p.2 • v)
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℂ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)
  have da : HasStrictFDerivAt (f ∘ F) (L.comp A) (c,0) := by
    have eq : F (c,0)=(c,0) := by simp [F]
    exact (eq.symm ▸ der).comp (c,0) A.hasStrictFDerivAt
  let m := L (0,v)
  let e : ℝ≥0 := ⟨m/2,(half_pos pos).le⟩
  obtain ⟨V,near,approx⟩ := da.approximates_deriv_on_nhds (c:=e) (.inr (half_pos pos))
  obtain ⟨d,dp,ballIn⟩ := Metric.mem_nhds_iff.mp near
  have localSign (z y : ℝ) (hz : |z-c|<d) (hy : |y|<d) :
      (0<y → f (z,0)<f (z,y • v)) ∧ (y<0 → f (z,y • v)<f (z,0)) := by
    have inside (w : ℝ) (mw : |w|<d) : (z,w)∈V := by
      apply ballIn; rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
      exact max_lt hz mw
    have err := approx (z,y) (inside y hy) (z,0) (inside 0 (by simpa using! dp))
    have diff : ((z,y):ℝ × ℝ)-(z,0)=y • ((0,1):ℝ × ℝ) := by ext <;> simp
    have lin : (L.comp A) (y • ((0,1):ℝ × ℝ))=y*m := by
      rw [map_smul]; simp [A,m]
    rw [diff,lin,norm_smul,Real.norm_eq_abs] at err
    have est : |f (z,y • v)-f (z,0)-y*m| ≤ m/2*|y| := by
      simpa [F,Prod.norm_def,Real.norm_eq_abs,e] using! err
    constructor
    · intro yp; rw [abs_of_pos yp] at est
      nlinarith [(abs_le.mp est).1, mul_pos yp pos]
    · intro yn; rw [abs_of_neg yn] at est
      nlinarith [(abs_le.mp est).2, mul_neg_of_neg_of_pos yn pos]
  let H (y : ℝ × ℝ) := f (y.2,(y.1*(y.2-c)) • v)
  have continuousH : Continuous H := by unfold H; fun_prop
  let far := Icc (0:ℝ) 1 \ ball c d
  have komp : IsCompact far := isCompact_Icc.diff isOpen_ball
  have away : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z∈far, H (h,z)≠r := by
    apply komp.eventually_forall_of_forall_eventually
    intro z hz
    have ne : f (z,0)≠r := by
      intro hit
      exact hz.2 ((only z hz.1 hit).symm ▸ mem_ball_self dp)
    exact continuousH.continuousAt.eventually_ne (by simpa [H] using! ne)
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), h<1 := (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [away.filter_mono nhdsWithin_le_nhds,small,self_mem_nhdsWithin] with h out h1 hp
  intro z hz
  constructor
  · intro hit
    by_contra ne
    have close : z∈ball c d := by by_contra off; exact out z ⟨hz,off⟩ hit
    have zd : |z-c|<d := by simpa only [mem_ball,Real.dist_eq] using! close
    have yd : |h*(z-c)|<d := by rw [abs_mul,abs_of_pos hp]; exact (mul_le_of_le_one_left (abs_nonneg _) h1.le).trans_lt zd
    have sign := signs_at_unique_hit (cf.comp (continuous_id.prodMk continuous_const)) ends only hz
    rcases lt_or_gt_of_ne ne with before|after
    · exact ((localSign _ _ zd yd).2 (mul_neg_of_pos_of_neg hp (sub_neg.mpr before)) |>.trans (sign.1 before)).ne hit
    · exact ((sign.2 after).trans ((localSign _ _ zd yd).1 (mul_pos hp (sub_pos.mpr after)))).ne' hit
  · rintro rfl; simpa using! root

theorem small_tilt_at_regular_level (f : ℝ × ℂ → ℝ) (cf : Continuous f) {c r : ℝ}
    (root : f (c,0)=r) (ends : (f (0,0)<r ∧ r<f (1,0)) ∨ (f (1,0)<r ∧ r<f (0,0)))
    (only : ∀ z∈Icc (0:ℝ) 1, f (z,0)=r → z=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt f L (c,0)) (regular : L≠0) :
    ∃ v : ℂ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ z∈Icc (0:ℝ) 1, f (z,(h*(z-c)) • v)=r ↔ z=c) ∧ L (1,h • v)≠0 := by
  classical
  by_cases axis : L (1,0)=0
  · have side (A : (ℝ × ℂ) →L[ℝ] ℝ) (nonzero : A≠0) (ax : A (1,0)=0) : ∃ v : ℂ, 0<A (0,v) := by
      by_contra! none
      apply nonzero
      apply ContinuousLinearMap.ext; rintro ⟨x,w⟩
      have minus := none (-w)
      have neg : A (0,-w) = -A (0,w) := by rw [←map_neg]; apply congrArg A; ext <;> simp
      rw [neg] at minus
      have linear : ((x,w):ℝ × ℂ)= x • ((1,0):ℝ × ℂ) + (0,w) := by ext <;> simp
      change A (x,w)=0
      rw [linear,map_add,map_smul,ax,smul_zero,zero_add]
      linarith [none w]
    have slope (h : ℝ) (v : ℂ) : L (1,h • v)=h*L (0,v) := by
      have linear : ((1,h • v):ℝ × ℂ)=(1,0)+h • ((0,v):ℝ × ℂ) := by ext <;> simp
      rw [linear,map_add,map_smul,axis,zero_add,smul_eq_mul]
    rcases ends with inc|dec
    · obtain ⟨v,up⟩ := side L regular axis
      refine ⟨v,?_⟩
      filter_upwards [increasing_tilt_preserves_level f cf root inc only der v up,self_mem_nhdsWithin] with h hit pos
      exact ⟨hit,slope h v ▸ mul_ne_zero (ne_of_gt pos) up.ne'⟩
    · obtain ⟨v,up⟩ := side (-L) (neg_ne_zero.mpr regular) (by simpa only [ContinuousLinearMap.neg_apply,neg_eq_zero] using! axis)
      have opposite := increasing_tilt_preserves_level (-f) cf.neg (congrArg Neg.neg root)
        ⟨neg_lt_neg dec.2,neg_lt_neg dec.1⟩ (fun z hz hit => only z hz (neg_injective hit)) der.neg v up
      refine ⟨v,?_⟩
      filter_upwards [opposite,self_mem_nhdsWithin] with h hit pos
      have nz : L (0,v)≠0 := by intro bad; simp only [ContinuousLinearMap.neg_apply,bad,neg_zero,lt_self_iff_false] at up
      exact ⟨by simpa only [Pi.neg_apply,neg_inj] using! hit,slope h v ▸ mul_ne_zero (ne_of_gt pos) nz⟩
  · refine ⟨0,.of_forall (fun h => ⟨?_,by simpa using! axis⟩)⟩
    intro z hz; simp only [smul_zero]
    exact ⟨only z hz,fun e => e ▸ root⟩

end
end Trefoil.Tangle
