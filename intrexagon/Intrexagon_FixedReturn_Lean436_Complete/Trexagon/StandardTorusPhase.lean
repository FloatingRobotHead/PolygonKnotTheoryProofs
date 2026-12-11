import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.Diagram.StandardMatch
open Real Set
noncomputable section

noncomputable def mirrorPoint (t : ℝ) : torusTrefoil true :=
  ⟨liftPoint (torusScreen t) (-torusHeight t), ⟨t,rfl⟩⟩

noncomputable def radialSize (x : torusTrefoil true) : ℝ :=
  max 1 (√((x.val 0)^2+(x.val 1)^2))

noncomputable def doubleAngle (x : torusTrefoil true) : Plane :=
  (x.val 0/radialSize x,x.val 1/radialSize x)

noncomputable def phase (x : torusTrefoil true) : Plane :=
  ((radialSize x-2)*(doubleAngle x).1 - x.val 2*(doubleAngle x).2,
   -x.val 2*(doubleAngle x).1 - (radialSize x-2)*(doubleAngle x).2)

theorem continuous_angles : Continuous doubleAngle ∧ Continuous phase := by
  have coord (i : Fin 3) : Continuous (fun x : torusTrefoil true => x.val i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) i).continuous.comp continuous_subtype_val
  have cr : Continuous radialSize := continuous_const.max (continuous_sqrt.comp (((coord 0).pow 2).add ((coord 1).pow 2)))
  have rn (x : torusTrefoil true) : radialSize x ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left ..))
  have cd : Continuous doubleAngle := ((coord 0).div cr rn).prodMk ((coord 1).div cr rn)
  exact ⟨cd,(((cr.sub continuous_const).mul cd.fst).sub ((coord 2).mul cd.snd)).prodMk
    (((coord 2).neg.mul cd.fst).sub ((cr.sub continuous_const).mul cd.snd))⟩

theorem angles_at (t : ℝ) :
    doubleAngle (mirrorPoint t)=(cos (2*t),sin (2*t)) ∧
    phase (mirrorPoint t)=(cos t,sin t) := by
  have hr : 1 ≤ radius t := by dsimp [radius]; linarith [neg_one_le_cos (3*t)]
  have hr' : radius t ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr)
  have rr : radialSize (mirrorPoint t) = radius t := by
    change max 1 (√((radius t * cos (2*t))^2 + (radius t*sin (2*t))^2)) = _
    rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq_eq_abs,
      abs_of_nonneg (zero_le_one.trans hr),max_eq_right hr]
  have dd : doubleAngle (mirrorPoint t)=(cos (2*t),sin (2*t)) := by
    unfold doubleAngle; rw [rr]
    apply Prod.ext <;> change radius t * _ / radius t = _ <;> field_simp
  refine ⟨dd,?_⟩
  unfold phase; rw [dd,rr]
  change ((radius t-2)*cos (2*t)-(-sin (3*t))*sin (2*t),
    -(-sin (3*t))*cos (2*t)-(radius t-2)*sin (2*t))=_
  rw [show radius t-2=cos (3*t) by dsimp [radius]; ring]
  have ang : 3*t-2*t=t := by ring
  have eqC := cos_sub (3*t) (2*t)
  have eqS := sin_sub (3*t) (2*t)
  rw [ang] at eqC eqS
  apply Prod.ext <;> dsimp <;> linarith

theorem mirrorPoint_onto : Function.Surjective mirrorPoint := by
  rintro ⟨x,t,rfl⟩
  exact ⟨t,rfl⟩

theorem positive_seam {x : torusTrefoil true} (h : (phase x).2=0) :
    doubleAngle x = (1,0) := by
  obtain ⟨t,rfl⟩ := mirrorPoint_onto x
  rw [(angles_at t).2] at h
  rw [(angles_at t).1]
  change sin t=0 at h
  have c := cos_sq_add_sin_sq t
  apply Prod.ext
  · dsimp; rw [cos_two_mul]; nlinarith [h]
  · simp [sin_two_mul,h]

theorem negative_seam {x : torusTrefoil true} (h : (phase x).1=0) :
    doubleAngle x = (-1,0) := by
  obtain ⟨t,rfl⟩ := mirrorPoint_onto x
  rw [(angles_at t).2] at h
  rw [(angles_at t).1]
  change cos t=0 at h
  simp [cos_two_mul,sin_two_mul,h]

end
end Trefoil.Diagram.StandardMatch
