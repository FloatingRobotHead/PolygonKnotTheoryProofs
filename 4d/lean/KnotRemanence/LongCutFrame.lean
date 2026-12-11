module

public import KnotRemanence.LongCutClosure
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

def pullComplex (p : PullSpace) : ℂ := ⟨p 0,p 1⟩

def pullComplexHomeomorph : PullSpace ≃ₜ ℂ × ℝ where
  toFun p := (pullComplex p,p 2)
  invFun z := pullPoint z.1.re z.1.im z.2
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨⟨x,y⟩,z⟩
    rfl
  continuous_toFun := by
    have h₀ : Continuous (fun p : PullSpace => (p 0:ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_apply 0)
    have h₁ : Continuous (fun p : PullSpace => (p 1:ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_apply 1)
    have h : Continuous pullComplex := (h₀.add (h₁.mul_const Complex.I)).congr
      (by intro p; apply Complex.ext <;> simp [pullComplex])
    exact h.prodMk (continuous_apply 2)
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd

theorem pullComplex_eq_iff {p q : PullSpace} :
    pullComplex p = pullComplex q ↔ pullProjection p = pullProjection q := by
  constructor
  · intro h
    exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  · intro h
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem pullComplex_sub_smul (p v : PullSpace) (t : ℝ) :
    pullComplex (p+t • v-p) = (t:ℂ)*pullComplex v := by
  apply Complex.ext
  · change p 0+t*v 0-p 0 = ((t:ℂ)*pullComplex v).re
    simp [Complex.mul_re,pullComplex]
  · change p 1+t*v 1-p 1 = ((t:ℂ)*pullComplex v).im
    simp [Complex.mul_im,pullComplex]

def cutFrameMultiplier (w : ℂ) (t : unitInterval) : ℂ :=
  (((1-(t:ℝ))+(t:ℝ)*‖w‖⁻¹ : ℝ) : ℂ) *
    Complex.exp (-(t:ℝ) * ((Complex.arg w : ℝ):ℂ) * Complex.I)

theorem cutFrameMultiplier_ne_zero {w : ℂ} (hw : w ≠ 0) (t : unitInterval) :
    cutFrameMultiplier w t ≠ 0 := by
  have hp := verticalAffineScale_pos (fun _ => ‖w‖⁻¹)
    (fun _ => inv_pos.mpr (norm_pos_iff.mpr hw)) t (0,0)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.exp_ne_zero _)

theorem cutFrameMultiplier_continuous (w : ℂ) : Continuous (cutFrameMultiplier w) := by
  have ht : Continuous (fun t : unitInterval => (t:ℝ)) := continuous_subtype_val
  have htc := Complex.continuous_ofReal.comp ht
  exact (Complex.continuous_ofReal.comp ((continuous_const.sub ht).add (ht.mul_const _))).mul
    (Complex.continuous_exp.comp ((htc.neg.mul_const _).mul_const _))

theorem cutFrameMultiplier_final {w : ℂ} (hw : w ≠ 0) : cutFrameMultiplier w 1 * w = 1 := by
  have hi : ((‖w‖:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  let z := Complex.exp ((Complex.arg w : ℂ) * Complex.I)
  have he : cutFrameMultiplier w 1 = (((‖w‖:ℝ):ℂ))⁻¹ * z⁻¹ := by
    have h₀ : ((1:unitInterval):ℝ) = 1 := rfl
    unfold cutFrameMultiplier z
    rw [h₀]
    simp only [sub_self,one_mul,zero_add,Complex.ofReal_inv,Complex.ofReal_one]
    rw [show -(1:ℂ) * (Complex.arg w : ℂ) * Complex.I = -((Complex.arg w : ℂ) * Complex.I) by ring,
      Complex.exp_neg]
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  rw [he]
  calc
    _ = (((‖w‖:ℝ):ℂ))⁻¹ * z⁻¹ * (((‖w‖:ℝ):ℂ) * z) := by
      congr 1
      exact (Complex.norm_mul_exp_arg_mul_I w).symm
    _ = 1 := by field_simp

def complexPlaneMotion (a : unitInterval → ℂ) (ha : Continuous a)
    (hne : ∀ t, a t ≠ 0) (hzero : a 0 = 1) : AmbientIsotopy (ℂ × ℝ) where
  homeomorph t := {
    toFun z := (a t*z.1,z.2)
    invFun z := ((a t)⁻¹*z.1,z.2)
    left_inv := fun ⟨x,y⟩ => Prod.ext (by simp [hne]) rfl
    right_inv := fun ⟨x,y⟩ => Prod.ext (by simp [hne]) rfl
    continuous_toFun := (continuous_const.mul continuous_fst).prodMk continuous_snd
    continuous_invFun := (continuous_const.mul continuous_fst).prodMk continuous_snd }
  continuous := ((ha.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)
  continuous_symm := (((ha.inv₀ hne).comp continuous_fst).mul
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  start := by
    apply Homeomorph.ext
    intro z
    exact Prod.ext (by change a 0*z.1 = z.1; simp [hzero]) rfl

def cutFramePlanar (w : ℂ) (hw : w ≠ 0) : AmbientIsotopy PullSpace :=
  (complexPlaneMotion (cutFrameMultiplier w) (cutFrameMultiplier_continuous w)
    (cutFrameMultiplier_ne_zero hw) (by simp [cutFrameMultiplier])).conjugate pullComplexHomeomorph

def cutFrameVertical (z : ℝ) : AmbientIsotopy PullSpace :=
  verticalAffineIsotopy (fun _ => 1) (fun p => -z*p.1) continuous_const
    (continuous_fst.const_mul _) (fun _ => zero_lt_one)

def cutFrame (p v : PullSpace) (hv : pullComplex v ≠ 0) : AmbientIsotopy PullSpace :=
  (cutTranslation (-p)).trans ((cutFramePlanar (pullComplex v) hv).trans (cutFrameVertical (v 2)))

theorem cutFrame_endpoint (p v : PullSpace) (hv : pullComplex v ≠ 0) (x : PullSpace) :
    let w := cutFrameMultiplier (pullComplex v) 1 * pullComplex (x-p)
    (cutFrame p v hv).homeomorph 1 x = pullPoint w.re w.im ((x 2-p 2)-v 2*w.re) := by
  have htrans : (cutTranslation (-p)).homeomorph 1 x = x-p := by
    change x + ((1:unitInterval):ℝ) • (-p) = x-p
    simp [sub_eq_add_neg]
  unfold cutFrame
  change (cutFrameVertical (v 2)).homeomorph 1
    ((cutFramePlanar (pullComplex v) hv).homeomorph 1 ((cutTranslation (-p)).homeomorph 1 x)) = _
  rw [htrans]
  unfold cutFrameVertical
  rw [verticalAffineIsotopy_end]
  funext i
  fin_cases i
  · rfl
  · rfl
  · let w := cutFrameMultiplier (pullComplex v) 1 * pullComplex (x-p)
    change 1*(x 2-p 2)+(-v 2)*w.re = (x 2-p 2)-v 2*w.re
    ring

/-- Flatten a marked straight edge by an ambient isotopy. Projection
fibers and the relative heights of points in each fiber are preserved. -/
theorem cutFrame_flattens (p v : PullSpace) (hv : pullComplex v ≠ 0) (s : ℝ) :
    (cutFrame p v hv).homeomorph 1 (p+s • v) = pullPoint s 0 0 := by
  rw [cutFrame_endpoint,pullComplex_sub_smul,mul_left_comm,cutFrameMultiplier_final hv,mul_one]
  funext i
  fin_cases i
  · rfl
  · rfl
  · change p 2+s*v 2-p 2-v 2*s = 0
    ring

theorem cutFrame_same_fibers (p v : PullSpace) (hv : pullComplex v ≠ 0) (x y : PullSpace) :
    pullProjection ((cutFrame p v hv).homeomorph 1 x) =
      pullProjection ((cutFrame p v hv).homeomorph 1 y) ↔
    pullProjection x = pullProjection y := by
  simp only [← pullComplex_eq_iff,cutFrame_endpoint]
  change cutFrameMultiplier (pullComplex v) 1 * pullComplex (x-p) =
    cutFrameMultiplier (pullComplex v) 1 * pullComplex (y-p) ↔ _
  have hsub (z : PullSpace) : pullComplex (z-p) = pullComplex z-pullComplex p := by
    apply Complex.ext <;> rfl
  rw [mul_right_inj' (cutFrameMultiplier_ne_zero hv 1),hsub,hsub,sub_left_inj]

theorem cutFrame_same_height_order (p v : PullSpace) (hv : pullComplex v ≠ 0)
    {x y : PullSpace} (he : pullProjection x = pullProjection y) :
    (cutFrame p v hv).homeomorph 1 x 2 < (cutFrame p v hv).homeomorph 1 y 2 ↔ x 2 < y 2 := by
  have hxs : pullComplex (x-p) = pullComplex (y-p) := by
    obtain he := pullComplex_eq_iff.mpr he
    apply Complex.ext
    · change x 0-p 0 = y 0-p 0
      rw [show x 0 = y 0 from congrArg Complex.re he]
    · change x 1-p 1 = y 1-p 1
      rw [show x 1 = y 1 from congrArg Complex.im he]
  rw [cutFrame_endpoint,cutFrame_endpoint,hxs]
  let w := cutFrameMultiplier (pullComplex v) 1 * pullComplex (y-p)
  change x 2-p 2-v 2*w.re < y 2-p 2-v 2*w.re ↔ _
  rw [sub_lt_sub_iff_right,sub_lt_sub_iff_right]

def cutFramePlanarLinear (a : ℂ) (u : ProjectionPlane) : ProjectionPlane :=
  (a.re*u.1-a.im*u.2,a.im*u.1+a.re*u.2)

theorem cutFramePlanarLinear_det (a : ℂ) (u v : ProjectionPlane) :
    pullPlaneDet (cutFramePlanarLinear a u) (cutFramePlanarLinear a v) =
      ‖a‖^2 * pullPlaneDet u v := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold cutFramePlanarLinear pullPlaneDet
  dsimp
  ring

theorem cutFrame_projected_tangent (p v : PullSpace) (hv : pullComplex v ≠ 0)
    (γ : ℝ → PullSpace) {t : ℝ} (u : ProjectionPlane)
    (h₁ : HasDerivAt (fun s => γ s 0) u.1 t) (h₂ : HasDerivAt (fun s => γ s 1) u.2 t) :
    HasDerivAt (fun s => pullProjection ((cutFrame p v hv).homeomorph 1 (γ s)))
      (cutFramePlanarLinear (cutFrameMultiplier (pullComplex v) 1) u) t := by
  let a := cutFrameMultiplier (pullComplex v) 1
  have he (s : ℝ) : pullProjection ((cutFrame p v hv).homeomorph 1 (γ s)) =
    (a.re*(γ s 0-p 0)-a.im*(γ s 1-p 1), a.im*(γ s 0-p 0)+a.re*(γ s 1-p 1)) := by
    rw [cutFrame_endpoint]
    change ((a*pullComplex (γ s-p)).re,(a*pullComplex (γ s-p)).im) = _
    apply Prod.ext
    · simp [Complex.mul_re,pullComplex,Pi.sub_apply]
    · simp [Complex.mul_im,pullComplex,Pi.sub_apply]
      ring
  simp_rw [he]
  exact (((h₁.sub_const _).const_mul _).sub ((h₂.sub_const _).const_mul _)).prodMk
    (((h₁.sub_const _).const_mul _).add ((h₂.sub_const _).const_mul _))

/-- A periodic embedded diagram whose initial arc is a straight edge
with nonzero projection admits a long cut in the original closure class. -/
theorem periodic_affine_diagram_long_cut (p : ℝ → PullSpace) (hp : Continuous p)
    (hper : Function.Periodic p 1) (hinj : InjOn p (Ico (0:ℝ) 1))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1)
    (v : PullSpace) (hv : pullComplex v ≠ 0)
    (hedge : ∀ t ∈ Icc (0:ℝ) η, p t = p 0 + t • v)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Ioo (0:ℝ) 1)
    (hexact : ∀ t ∈ Ico (0:ℝ) 1, ∀ u ∈ Ico (0:ℝ) 1,
      t ≠ u → pullProjection (p t) = pullProjection (p u) → t ∈ S) :
    ∃ (c C : ℝ) (A : FlatCutCurve) (H : AmbientIsotopy (OnePoint PullSpace)),
      c ∈ Ioo 0 η ∧ (∀ t, A.curve t =
        (cutFrame (p 0) v hv).homeomorph 1 (p (c+t)) -
          (cutFrame (p 0) v hv).homeomorph 1 (p c)) ∧
      (∀ t ∈ S, t-c ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2 * cutPlaneSquare (A.curve t)) ∧
      IsEmbedding (A.long C) ∧ (∀ t ≤ -A.radius, A.long C t = pullPoint t 0 0) ∧
      (∀ t ≥ A.radius, A.long C t = pullPoint t 0 0) ∧
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (p '' Icc 0 1) =
        insert OnePoint.infty (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  let F := cutFrame (p 0) v hv
  let q : ℝ → PullSpace := F.homeomorph 1 ∘ p
  have hq : Continuous q := (F.homeomorph 1).continuous.comp hp
  have hqper : Function.Periodic q 1 := fun t => congrArg (F.homeomorph 1) (hper t)
  have hqi : InjOn q (Ico (0:ℝ) 1) := (F.homeomorph 1).injective.comp_injOn hinj
  have hflat (t : ℝ) (ht : t ∈ Icc (0:ℝ) η) : q t = pullPoint t 0 0 := by
    exact (congrArg (F.homeomorph 1) (hedge t ht)).trans (cutFrame_flattens (p 0) v hv t)
  have hqexact (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1)
      (hne : t ≠ u) (he : pullProjection (q t) = pullProjection (q u)) : t ∈ S :=
    hexact t ht u hu hne ((cutFrame_same_fibers (p 0) v hv (p t) (p u)).mp he)
  obtain ⟨c,C,A,H,hc,hA,hmid,hcone,hemb,hl,hr,hH⟩ :=
    periodic_diagram_long_cut q hq hqper hqi η hη hη' hflat S hS hqexact
  refine ⟨c,C,A,F.onePoint.trans H,hc,hA,hmid,hcone,hemb,hl,hr,?_⟩
  change (fun x => H.homeomorph 1 (F.onePoint.homeomorph 1 x)) '' _ = _
  rw [← image_image (H.homeomorph 1) (F.onePoint.homeomorph 1)]
  have he : F.onePoint.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (p '' Icc 0 1) =
    ((↑) : PullSpace → OnePoint PullSpace) '' (q '' Icc 0 1) := by
    simp only [image_image]
    rfl
  rw [he,hH]

end
end KnotRemanence
