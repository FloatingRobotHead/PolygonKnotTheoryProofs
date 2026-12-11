import TrexagonCompat
import NondevelopableComparisonChart
import RulingWallFrame

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

noncomputable def coordinateComparisonChart (m p r l d : ℝ) (rn : r≠0) (ln : l≠0) (dn : d≠0) :
    (Fin 3 → ℝ) ≃ₜ (ℝ × ℂ) where
  toFun v := (((v 0+m*v 1-p)/r+1)/2,comparisonScreen l d p (v 1) (v 2))
  invFun w := ![p+r*(2*w.1-1)-m*(w.2.re/l),w.2.re/l,w.2.im/d+p*(w.2.re/l)]
  left_inv v := by
    funext i
    fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,comparisonScreen_re,comparisonScreen_im]
    all_goals field_simp <;> ring
    all_goals first | rfl | ring
  right_inv w := by
    apply Prod.ext
    · simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.vecHead,Matrix.vecTail]
      field_simp <;> ring
    · apply Complex.ext
      · simp only [comparisonScreen_re,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.vecHead,Matrix.vecTail]
        field_simp <;> ring
      · simp only [comparisonScreen_im]
        change d * (w.2.im/d+p*(w.2.re/l)-p*(w.2.re/l)) = w.2.im
        field_simp [dn,ln] <;> ring
  continuous_toFun := by
    dsimp [comparisonScreen]
    fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun w : ℝ × ℂ => p+r*(2*w.1-1)-m*(w.2.re/l))
      fun_prop
    · change Continuous (fun w : ℝ × ℂ => w.2.re/l)
      fun_prop
    · change Continuous (fun w : ℝ × ℂ => w.2.im/d+p*(w.2.re/l))
      fun_prop

namespace RulingFrame
open private basis from RulingWallFrame
variable {K : AnalyticKnot} {a t : ℝ} (F : RulingFrame K a t)

noncomputable def coordinatesEquiv : Space ≃L[ℝ] (Fin 3 → ℝ) := (basis F).equivFunL

@[simp] theorem coordinatesEquiv_apply (X : Space) (i : Fin 3) :
    F.coordinatesEquiv X i=F.coord i X := rfl

noncomputable def comparisonChart (m p r l d : ℝ) (rn : r≠0) (ln : l≠0) (dn : d≠0) :
    Space ≃ₜ (ℝ × ℂ) :=
  ((Homeomorph.subRight (K.curve a)).trans (basis F).equivFunL.toHomeomorph).trans
    (coordinateComparisonChart m p r l d rn ln dn)

theorem comparisonChart_apply (m p r l d : ℝ) (rn : r≠0) (ln : l≠0) (dn : d≠0)
    (X : Space) :
    F.comparisonChart m p r l d rn ln dn X =
      (((F.coord 0 (X-K.curve a)+m*F.coord 1 (X-K.curve a)-p)/r+1)/2,
        comparisonScreen l d p (F.coord 1 (X-K.curve a)) (F.coord 2 (X-K.curve a))) := rfl

theorem comparisonChart_symm_apply (m p r l d : ℝ) (rn : r≠0) (ln : l≠0) (dn : d≠0)
    (w : ℝ × ℂ) :
    (F.comparisonChart m p r l d rn ln dn).symm w =
      F.coordinatesEquiv.symm ![p+r*(2*w.1-1)-m*(w.2.re/l),
        w.2.re/l,w.2.im/d+p*(w.2.re/l)] + K.curve a := rfl

theorem comparisonChart_source (m p r l d : ℝ) (rn : r≠0) (ln : l≠0) (dn : d≠0)
    (s : C(Time,ℝ))
    (station : ∀ v, F.site 0 (s v)+m*F.site 1 (s v)=p+r*(2*(v:ℝ)-1)) (v : Time) :
    (F.comparisonChart m p r l d rn ln dn).symm
      (v.val,sourceGraph (F.site 1) (F.site 2) (F.site_smooth 1).continuous
        (F.site_smooth 2).continuous l d p s v)=K.curve (s v) := by
  apply (F.comparisonChart m p r l d rn ln dn).injective
  rw [Homeomorph.apply_symm_apply,comparisonChart_apply]
  apply Prod.ext
  · change (v:ℝ)=((F.site 0 (s v)+m*F.site 1 (s v)-p)/r+1)/2
    rw [station]
    field_simp <;> ring
  · rfl

private theorem chord_coord (A B : Space) (f : ℝ) (i : Fin 3) :
    F.coord i (edge A B f-K.curve a)=
      (1-f)*F.coord i (A-K.curve a)+f*F.coord i (B-K.curve a) := by
  rw [show edge A B f-K.curve a=(1-f) • (A-K.curve a)+f • (B-K.curve a) by
    unfold edge
    module]
  simp only [map_add,map_smul,smul_eq_mul]

theorem comparisonChart_chord (m p r l d : ℝ) (rn : r≠0) (ln : l≠0) (dn : d≠0)
    (A B : Space) (f : C(Time,ℝ))
    (station : ∀ v,
      (1-f v)*F.coord 0 (A-K.curve a)+f v*F.coord 0 (B-K.curve a)+
        m*((1-f v)*F.coord 1 (A-K.curve a)+f v*F.coord 1 (B-K.curve a))=
          p+r*(2*(v:ℝ)-1)) (v : Time) :
    (F.comparisonChart m p r l d rn ln dn).symm
      (v.val,chordGraph (F.coord 1 (A-K.curve a)) (F.coord 2 (A-K.curve a))
        (F.coord 1 (B-K.curve a)) (F.coord 2 (B-K.curve a)) l d p f v)=edge A B (f v) := by
  apply (F.comparisonChart m p r l d rn ln dn).injective
  rw [Homeomorph.apply_symm_apply,comparisonChart_apply]
  simp only [F.chord_coord]
  apply Prod.ext
  · rw [station]
    field_simp <;> ring
  · rfl

end RulingFrame
end
end Trefoil.Nondevelopable
