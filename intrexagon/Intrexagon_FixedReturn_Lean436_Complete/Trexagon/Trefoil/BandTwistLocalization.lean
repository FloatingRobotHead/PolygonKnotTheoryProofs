import TrexagonCompat
import CrossingBands
import StandardTorusRadial

namespace Trefoil.Tangle
open Set Metric Diagram.TwoStrand
noncomputable section

private noncomputable def diskFactor (a b r : ℝ) := rayMap a 1 b 1 (max r a) / max r a

private theorem diskFactor_radius {a b r : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    0 ≤ diskFactor a b r ∧ diskFactor a b r * r = rayMap a 1 b 1 r := by
  have den := ha.1.trans_le (le_max_right r a)
  constructor
  · exact div_nonneg (rayMap_nonneg ha.1 hb.1 hb.2.le (hr.trans (le_max_left ..))) den.le
  · rcases le_total r a with lo|hi
    · simp [diskFactor,max_eq_right lo,rayMap_low ha.2.le lo,rayMap_low ha.2.le le_rfl,ha.1.ne']
    · simp [diskFactor,max_eq_left hi,(ha.1.trans_le hi).ne']

private noncomputable def diskScale (a b : ℝ) (x : ℂ) := (diskFactor a b ‖x‖ : ℂ)*x

private theorem diskScale_undo {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (x : ℂ) :
    diskScale b a (diskScale a b x)=x := by
  have size {j k : ℝ} (hj : j ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) (y : ℂ) :
      ‖diskScale j k y‖ = rayMap j 1 k 1 ‖y‖ := by
    obtain ⟨pos,eq⟩ := diskFactor_radius hj hk (norm_nonneg y)
    simpa [diskScale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos] using! eq
  by_cases z : x=0
  · simp [z,diskScale]
  have prod : diskFactor b a ‖diskScale a b x‖ * diskFactor a b ‖x‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr z)
    rw [one_mul,mul_assoc,(diskFactor_radius ha hb (norm_nonneg x)).2,← size ha hb x,
      (diskFactor_radius hb ha (norm_nonneg _)).2,size ha hb,
      rayMap_inverse ha.1 hb.1 ha.2.le hb.2.le (iff_of_false ha.2.ne hb.2.ne)]
  change (_ : ℂ)*((_:ℂ)*x) = x
  rw [← mul_assoc,← Complex.ofReal_mul,prod,Complex.ofReal_one,one_mul]

private theorem continuous_diskScale {Z : Type*} [TopologicalSpace Z] {a b : Z → ℝ} {x : Z → ℂ}
    (ca : Continuous a) (cb : Continuous b) (cx : Continuous x)
    (ha : ∀ z, a z ∈ Ioo (0:ℝ) 1) (hb : ∀ z, b z ∈ Ioo (0:ℝ) 1) :
    Continuous (fun z => diskScale (a z) (b z) (x z)) := by
  let den := fun z => max ‖x z‖ (a z)
  have cd : Continuous den := cx.norm.max ca
  have pos (z) : 0 < den z := (ha z).1.trans_le (le_max_right ..)
  exact (Complex.continuous_ofReal.comp ((continuous_rayMap ca continuous_const cb continuous_const cd
    (fun z => (ha z).1) (fun z => (hb z).2.le) (fun z eq => ((ha z).2.ne eq).elim)).div cd
      (fun z => (pos z).ne'))).mul cx

private noncomputable def diskTurn (a θ : ℝ) (x : ℂ) : ℂ :=
  Complex.exp ((θ * max 0 (min 1 ((1-‖x‖)/(1-a))) : ℝ) * Complex.I) * x

private theorem diskTurn_norm (a θ : ℝ) (x : ℂ) : ‖diskTurn a θ x‖=‖x‖ := by
  unfold diskTurn
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem diskTurn_undo (a θ : ℝ) (x : ℂ) : diskTurn a (-θ) (diskTurn a θ x)=x := by
  unfold diskTurn at *
  have n := diskTurn_norm a θ x
  unfold diskTurn at n
  rw [n]
  simp only [neg_mul,Complex.ofReal_neg,Complex.exp_neg,← mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]

private theorem continuous_diskTurn {Z : Type*} [TopologicalSpace Z] {a θ : Z → ℝ} {x : Z → ℂ}
    (ca : Continuous a) (ct : Continuous θ) (cx : Continuous x) (ha : ∀ z, a z < 1) :
    Continuous (fun z => diskTurn (a z) (θ z) (x z)) := by
  unfold diskTurn
  fun_prop (disch := exact fun z => (sub_pos.mpr (ha z)).ne')

private theorem disk_action_inner {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    {x : ℂ} (hx : ‖x‖ ≤ a) (θ : ℝ) :
    diskScale a b (diskTurn a θ x) = (b/a : ℝ) * Complex.exp ((θ:ℂ)*Complex.I) * x := by
  have one : 1 ≤ (1-‖x‖)/(1-a) := (one_le_div (sub_pos.mpr ha.2)).mpr (by linarith)
  simp [diskScale,diskTurn_norm,diskFactor,max_eq_right hx,rayMap_low ha.2.le le_rfl,
    diskTurn,min_eq_left one,ha.1.ne',mul_assoc]

private theorem disk_action_outer {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {x : ℂ} (hx : 1 ≤ ‖x‖) (θ : ℝ) :
    diskScale a b (diskTurn a θ x)=x := by
  have out : min 1 ((1-‖x‖)/(1-a)) ≤ 0 :=
    (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr ha.2.le))
  simp [diskTurn,max_eq_left out,diskScale,diskFactor,max_eq_left (ha.2.le.trans hx),
    rayMap_high ha.1 ha.2.le (fun h => (ha.2.ne h).elim) hx,(zero_lt_one.trans_le hx).ne']

private theorem disk_action_id {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (x : ℂ) :
    diskScale a a (diskTurn a 0 x)=x := by
  simp [diskTurn,diskScale,diskFactor,rayMap_id ha.1 ha.2.le,(ha.1.trans_le (le_max_right ‖x‖ a)).ne']

private theorem disk_action_motion (a b θ : C(ℝ,ℝ)) (ha : ∀ s, a s ∈ Ioo (0:ℝ) 1)
    (hb : ∀ s, b s ∈ Ioo (0:ℝ) 1) :
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Continuous (fun v : Time × (ℝ × ℂ) => H v.1 v.2) ∧
      Continuous (fun v : Time × (ℝ × ℂ) => (H v.1).symm v.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t s x, 1 ≤ ‖x‖ ∨ (a s=b s ∧ θ s=0) → H t (s,x)=(s,x)) ∧
      ∀ s x, ‖x‖ ≤ a s → H 1 (s,x) = (s,(b s/a s : ℝ)*Complex.exp ((θ s:ℂ)*Complex.I)*x) := by
  let r (t : Time) (s : ℝ) := (1-t.val)*a s+t.val*b s
  have bounds t s : r t s ∈ Ioo (0:ℝ) 1 :=
    convex_Ioo 0 1 (ha s) (hb s) (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..)
  let f (t : Time) (p : ℝ × ℂ) := (p.1,diskScale (a p.1) (r t p.1) (diskTurn (a p.1) (t.val*θ p.1) p.2))
  let g (t : Time) (p : ℝ × ℂ) := (p.1,diskTurn (a p.1) (-(t.val*θ p.1)) (diskScale (r t p.1) (a p.1) p.2))
  have ca := a.continuous.comp (continuous_fst.comp (continuous_snd (X := Time) (Y := ℝ × ℂ)))
  have cr : Continuous (fun p : Time × (ℝ × ℂ) => r p.1 p.2.1) := by dsimp [r]; fun_prop
  have ct : Continuous (fun p : Time × (ℝ × ℂ) => p.1.val * θ p.2.1) := by fun_prop
  have cf : Continuous (fun p : Time × (ℝ × ℂ) => f p.1 p.2) :=
    continuous_snd.fst.prodMk (continuous_diskScale ca cr
      (continuous_diskTurn ca ct continuous_snd.snd (fun p => (ha _).2)) (fun _ => ha _) (fun _ => bounds _ _))
  have cg : Continuous (fun p : Time × (ℝ × ℂ) => g p.1 p.2) :=
    continuous_snd.fst.prodMk (continuous_diskTurn ca ct.neg
      (continuous_diskScale cr ca continuous_snd.snd (fun _ => bounds _ _) (fun _ => ha _)) (fun _ => (ha _).2))
  let H (t : Time) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := {
    toFun := f t, invFun := g t
    left_inv := fun ⟨s,x⟩ => by simp only [f,g,diskScale_undo (ha s) (bounds t s),diskTurn_undo]
    right_inv := fun ⟨s,x⟩ => by
      dsimp only [f,g]
      have undo (y : ℂ) := diskTurn_undo (a s) (-(t.val*θ s)) y
      simp only [neg_neg] at undo
      rw [undo,diskScale_undo (bounds t s) (ha s)]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,cg,?_,?_,?_⟩
  · rintro ⟨s,x⟩
    change f 0 (s,x) = _
    simp [f,r,disk_action_id (ha s)]
  · intro t s x h
    change f t (s,x) = _
    rcases h with out|⟨eq,z⟩
    · simp [f,disk_action_outer (ha s) out]
    · have same : r t s = a s := by dsimp [r]; rw [← eq]; ring
      simp [f,z,same,disk_action_id (ha s)]
  · intro s x hx
    change f 1 (s,x)=_
    simp [f,r,disk_action_inner (ha s) hx]

noncomputable def turnAngle (l r s : ℝ) := (2*Real.pi)*max 0 (min 1 ((s-l)/(r-l)))

theorem turnAngle_before {l r s : ℝ} (lr : l<r) (hs : s≤l) : turnAngle l r s=0 := by
  have ratio := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr lr.le)
  simp [turnAngle,max_eq_left ((min_le_right 1 _).trans ratio)]

theorem turnAngle_after {l r s : ℝ} (lr : l<r) (hs : r≤s) : turnAngle l r s=2*Real.pi := by
  have ratio := (one_le_div (sub_pos.mpr lr)).mpr (sub_le_sub_right hs l)
  simp [turnAngle,min_eq_left ratio]

open private strand_in_disk normalization_log from CrossingBands

noncomputable def LocalizedRibbonTwist (k m l r : ℝ) : Prop :=
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Continuous (fun v : Time × (ℝ × ℂ) => H v.1 v.2) ∧
      Continuous (fun v : Time × (ℝ × ℂ) => (H v.1).symm v.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t s x, s ≤ 0 ∨ 1 ≤ s ∨ 1 ≤ ‖x‖ → H t (s,x)=(s,x)) ∧
      (∀ z u : Time, H 1 (chordBand m (z,u)) =
        (z.val,Complex.exp ((turnAngle l r z.val : ℂ)*Complex.I)*(chordBand k (z,u)).2)) ∧
      ∀ z u : Time, z.val ≤ l ∨ r ≤ z.val → H 1 (chordBand m (z,u)) = chordBand k (z,u)

theorem localize_actual_band_twist {k m l r : ℝ} (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1})
    (hl : 0 < l) (lr : l < r) (hr : r < 1) :
    LocalizedRibbonTwist k m l r := by
  obtain ⟨L,L0,L1,moves⟩ := actual_band_full_twist sk sm lo hi
  let clip := projIcc (0:ℝ) 1 zero_le_one
  have cc : Continuous clip := (LipschitzWith.projIcc zero_le_one).continuous
  let rad (n : ℝ) : C(ℝ,ℝ) := ⟨fun x => ‖crossingStrand n (clip x)‖,
    ((crossingStrand n).continuous.comp cc).norm⟩
  let θ : C(ℝ,ℝ) := ⟨fun x => turnAngle l r (clip x) - (L (clip x)).im,by
    unfold turnAngle
    fun_prop⟩
  have size {n : ℝ} {sgn : Bool} (small : |n|<1/4)
      (rel : Relative 0 (crossingStrand n) 0 (halfTurn sgn) {0,1}) (s : ℝ) :
      rad n s ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨M,eq,_,_⟩ := normalization_log small rel
    change ‖crossingStrand n (clip s)‖ ∈ Ioo (0:ℝ) 1
    refine ⟨norm_pos_iff.mpr ?_,strand_in_disk small _⟩
    intro zero
    have impossible := eq (clip s)
    rw [zero,mul_zero] at impossible
    simpa [halfTurn,Complex.exp_ne_zero] using! impossible.symm
  obtain ⟨H,cf,ci,start,fix,point⟩ := disk_action_motion (rad m) (rad k) θ (size sm hi) (size sk lo)
  have faces (s : ℝ) (out : s≤0 ∨ 1≤s) : rad m s = rad k s ∧ θ s = 0 := by
    rcases out with left|right
    · have foot : clip s = (0:Time) := projIcc_of_le_left zero_le_one left
      simp [rad,θ,foot,L0,turnAngle_before lr hl.le,crossingStrand]
    · have foot : clip s = (1:Time) := projIcc_of_right_le zero_le_one right
      norm_num [rad,θ,foot,L1,turnAngle_after lr hr.le,crossingStrand]
  have send (z u : Time) : H 1 (chordBand m (z,u)) =
      (z.val,Complex.exp ((turnAngle l r z.val : ℂ)*Complex.I)*(chordBand k (z,u)).2) := by
    have foot : clip z.val=z := projIcc_val _ _
    have val (n : ℝ) : rad n z.val=‖crossingStrand n z‖ := by simp [rad,foot]
    have inner : ‖(chordBand m (z,u)).2‖ ≤ rad m z.val := by
      rw [val]; change ‖(u.val:ℂ)*crossingStrand m z‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) u.property.2
    have ratio : rad k z.val / rad m z.val = Real.exp (-(L z).re) := by
      have rail : Complex.exp (L z)*crossingStrand k z = crossingStrand m z := by
        simpa [chordBand] using! moves z 1
      have lengths := congrArg norm rail
      rw [norm_mul,Complex.norm_exp] at lengths
      rw [val,val,← lengths,Real.exp_neg]
      field_simp [(val k ▸ (size sk lo z.val).1).ne',(Real.exp_pos _).ne'] <;> ring
    change H 1 (z.val,(chordBand m (z,u)).2) = _
    rw [point z.val _ inner,ratio]
    refine Prod.ext rfl ?_
    change _ * _ * (chordBand m (z,u)).2 = _
    rw [← moves z u]
    have factor : (Real.exp (-(L z).re) : ℂ) * (Complex.exp ((θ z.val : ℂ)*Complex.I)*Complex.exp (L z)) =
        Complex.exp ((turnAngle l r z.val : ℂ)*Complex.I) := by
      rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
      congr 1
      dsimp only [θ,ContinuousMap.coe_mk]
      rw [foot,Complex.ofReal_sub,Complex.ofReal_neg,sub_mul]
      linear_combination (norm := ring) -(Complex.re_add_im (L z))
    calc
      _ = ((Real.exp (-(L z).re) : ℂ) * (Complex.exp ((θ z.val : ℂ)*Complex.I)*Complex.exp (L z))) *
          (chordBand k (z,u)).2 := by ring
      _ = _ := by rw [factor]
  refine ⟨H,cf,ci,start,fun t s x h => fix t s x (by
    rcases h with low|high|out
    · exact Or.inr (faces s (.inl low))
    · exact Or.inr (faces s (.inr high))
    · exact Or.inl out),send,?_⟩
  intro z u out
  rw [send]
  rcases out with low|high
  · simp [turnAngle_before lr low,chordBand]
  · simp [turnAngle_after lr high,Complex.exp_two_pi_mul_I,chordBand]

end
end Trefoil.Tangle
