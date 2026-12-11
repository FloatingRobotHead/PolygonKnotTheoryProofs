import TrexagonCompat
import Trefoil.PhysicalSwitchSurgery
import Trefoil.IsolatedBandSphere

namespace Trefoil.Nondevelopable
open Set Metric Tangle
open scoped Topology
noncomputable section

private noncomputable def halfSlope (a b x : ℝ) : ℝ := a * max x 0 + b * min x 0

private theorem halfSlope_right (a b : ℝ) {x : ℝ} (h : 0≤x) : halfSlope a b x=a*x := by
  simp [halfSlope,max_eq_left h,min_eq_right h]

private theorem halfSlope_left (a b : ℝ) {x : ℝ} (h : x≤0) : halfSlope a b x=b*x := by
  simp [halfSlope,max_eq_right h,min_eq_left h]

private theorem halfSlope_inverse {a b : ℝ} (ap : 0<a) (bp : 0<b) (x : ℝ) :
    halfSlope a⁻¹ b⁻¹ (halfSlope a b x)=x := by
  rcases le_total 0 x with right|left
  · rw [halfSlope_right _ _ right,halfSlope_right _ _ (mul_nonneg ap.le right),←mul_assoc,inv_mul_cancel₀ ap.ne',one_mul]
  · rw [halfSlope_left _ _ left,halfSlope_left _ _ (mul_nonpos_of_nonneg_of_nonpos bp.le left),
      ←mul_assoc,inv_mul_cancel₀ bp.ne',one_mul]

private noncomputable def gain (z : ℝ) : ℝ := 2 / max z (1-z)
private theorem gain_pos (z : ℝ) : 0 < gain z := by
  have pos : 0 < max z (1-z) := by rcases le_total z (1-z) with h|h <;> simp [max_eq_right, max_eq_left,h] <;> linarith
  exact div_pos (by norm_num) pos

private noncomputable def elbowScreen (p q : ℂ) (hp : p.re<0) (hq : 0<q.re) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := by
  let a := -2*p.re
  let b := 2*q.re
  let y := halfSlope (-2*p.im) (2*q.im)
  have ap : 0<a := by dsimp [a]; linarith
  have bp : 0<b := by dsimp [b]; linarith
  let ix := halfSlope a⁻¹ b⁻¹
  have back (v : ℝ) : ix (halfSlope a b v)=v := halfSlope_inverse ap bp v
  have forth (v : ℝ) : halfSlope a b (ix v)=v := by
    simpa [ix] using! halfSlope_inverse (inv_pos.mpr ap) (inv_pos.mpr bp) v
  let f (s : ℝ × ℂ) : ℝ × ℂ := (s.1,⟨halfSlope a b s.2.re,y s.2.re+gain s.1*s.2.im⟩)
  let g (s : ℝ × ℂ) : ℝ × ℂ := (s.1,⟨ix s.2.re,(s.2.im-y (ix s.2.re))/gain s.1⟩)
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · rintro ⟨z,v⟩; refine Prod.ext (by rfl) ?_; apply Complex.ext
    · exact back _
    · change (_-y (ix (halfSlope a b v.re)))/gain z=_
      rw [back]; field_simp [(gain_pos z).ne'] <;> ring
  · rintro ⟨z,v⟩; refine Prod.ext (by rfl) ?_; apply Complex.ext
    · exact forth _
    · change y _+gain z*((v.im-y _)/gain z)=v.im
      field_simp [(gain_pos z).ne'] <;> ring
  · have pos (z : ℝ × ℂ) : max z.1 (1-z.1)≠0 := by
      intro h; have n := gain_pos z.1; simp [gain,h] at n
    have pair : Continuous (fun s : ℝ × ℂ => (halfSlope a b s.2.re,y s.2.re+gain s.1*s.2.im)) := by
      dsimp [halfSlope,y,gain]; fun_prop (disch := assumption)
    exact continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp pair)
  · have pos (z : ℝ × ℂ) : max z.1 (1-z.1)≠0 := by
      intro h; have n := gain_pos z.1; simp [gain,h] at n
    have nz (z : ℝ × ℂ) : (2:ℝ)/max z.1 (1-z.1)≠0 := (gain_pos z.1).ne'
    have pair : Continuous (fun s : ℝ × ℂ => (ix s.2.re,(s.2.im-y (ix s.2.re))/gain s.1)) := by
      dsimp [halfSlope,y,ix,gain]; fun_prop (disch := assumption)
    exact continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp pair)

noncomputable def elbowBandBox (p q : ℂ) (hp : p.re<0) (hq : 0<q.re) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := by
  let shifted (z : ℝ) := elbow p 0 q (projIcc 0 1 zero_le_one z)
  have cs : Continuous shifted := (elbow p 0 q).continuous.comp continuous_projIcc
  let translate : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
    ⟨⟨fun s => (s.1,shifted s.1+s.2),fun s => (s.1,s.2-shifted s.1),
      fun s => Prod.ext rfl (add_sub_cancel_left ..),fun s => Prod.ext rfl (add_sub_cancel ..)⟩,
     continuous_fst.prodMk ((cs.comp continuous_fst).add continuous_snd),
     continuous_fst.prodMk (continuous_snd.sub (cs.comp continuous_fst))⟩
  exact (elbowScreen p q hp hq).trans translate

noncomputable def signedElbowHeight (b : Bool) : ℝ := if b then 1/8 else -(1/8)

theorem elbowBandBox_longitude (p q : ℂ) (hp : p.re<0) (hq : 0<q.re) (s : ℝ × ℂ) :
    (elbowBandBox p q hp hq s).1=s.1 := rfl

theorem elbowBandBox_material (p q : ℂ) (hp : p.re<0) (hq : 0<q.re) (b : Bool) (z u : Time) :
    elbowBandBox p q hp hq (chordBand (signedElbowHeight b) (z,u)) =
      (z.val,elbow p 0 q z+u.val • (elbow 0 (turnMark b) 0 z - elbow p 0 q z)) := by
  let x := (1-2*z.val)/2
  have up := u.property.1
  have clamp : projIcc 0 1 zero_le_one z.val=z := projIcc_of_mem _ z.property
  refine Prod.ext (by rfl) ?_
  change elbow p 0 q (projIcc 0 1 zero_le_one z.val) + _ = _
  rw [clamp]; apply congrArg (fun w : ℂ => elbow p 0 q z+w)
  let v : ℂ := (u.val:ℂ)*crossingStrand (signedElbowHeight b) z
  have lr : v.re = u.val*x := by simp [v,Complex.mul_re,crossingStrand,x]
  have li : v.im = u.val*(signedElbowHeight b*(1-(1-2*z.val)^2)) := by simp [v,Complex.mul_im,crossingStrand]
  change (⟨halfSlope (-2*p.re) (2*q.re) v.re,halfSlope (-2*p.im) (2*q.im) v.re+gain z.val*v.im⟩ : ℂ)=_
  rw [lr,li]
  rcases le_total z.val (1/2) with low|high
  · have x0 : 0≤x := by dsimp [x]; linarith
    have pos : 0<1-z.val := by linarith
    rw [halfSlope_right _ _ (mul_nonneg up x0),halfSlope_right _ _ (mul_nonneg up x0)]
    apply Complex.ext <;> cases b <;> simp [elbow,turnMark,signedElbowHeight,gain,x,
      max_eq_right (show z.val≤1-z.val by linarith),max_eq_left (show 0≤1-2*z.val by linarith),
      max_eq_right (show 2*z.val-1≤0 by linarith),Complex.real_smul] <;> field_simp [pos.ne'] <;> ring
  · have x0 : x≤0 := by dsimp [x]; linarith
    have pos : 0<z.val := by linarith
    rw [halfSlope_left _ _ (mul_nonpos_of_nonneg_of_nonpos up x0),halfSlope_left _ _ (mul_nonpos_of_nonneg_of_nonpos up x0)]
    apply Complex.ext <;> cases b <;> simp [elbow,turnMark,signedElbowHeight,gain,x,
      max_eq_left (show 1-z.val≤z.val by linarith),max_eq_right (show 1-2*z.val≤0 by linarith),
      max_eq_left (show 0≤2*z.val-1 by linarith),Complex.real_smul] <;> field_simp [pos.ne'] <;> ring

end
end Trefoil.Nondevelopable
