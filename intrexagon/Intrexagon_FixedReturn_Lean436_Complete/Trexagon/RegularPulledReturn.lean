import TrexagonCompat
import RegularSlabGraphs

namespace Trefoil.Cone
open Set
open scoped Topology
noncomputable section
namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

def repairPoint (B : LateralGraphBox K i) (l r k ε ζ : ℝ) (v : Time × Time) : Space :=
  B.chart.symm (v.2.val,B.bumpedReturnMovie l r k ε ζ v)

theorem repairPoint_continuous (B : LateralGraphBox K i) (l r k ε ζ : ℝ) :
    Continuous (B.repairPoint l r k ε ζ) :=
  B.chart.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (B.bumpedReturnMovie l r k ε ζ).continuous)

theorem repairPoint_coordinate (B : LateralGraphBox K i) (l r k ε ζ : ℝ)
    (v : Time × Time) :
    B.observation (B.repairPoint l r k ε ζ v)=B.L+(B.R-B.L)*v.2.val := by
  change B.observation (B.repairedSpatial l r k ε ζ v.1 v.2)=_
  exact B.repairedSpatial_coordinate l r k ε ζ v.1 v.2

theorem repairPoint_inverse_on_raw
    (B : LateralGraphBox K i) (a l r k ε ζ : ℝ)
    (H : Time → Space ≃ₜ Space)
    (raw : ∀ v : Time × Time,
      B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)∈Ioo (0:ℝ) 1 ∧
      B.chart (edge (K.curve a) (K.curve ((1-v.1.val)*l+v.1.val*r))
        (B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)))=
          (v.2.val,B.returnMovie l r v))
    (chord : ∀ u f, f∈Icc (0:ℝ) 1 →
      H u (edge (K.curve a) (K.curve l) f)=
        edge (K.curve a) (K.curve ((1-u.val)*l+u.val*r)) f)
    (v : Time × Time)
    (unrepaired : B.bumpedReturnMovie l r k ε ζ v=B.returnMovie l r v) :
    (H v.1).symm (B.repairPoint l r k ε ζ v)=
      edge (K.curve a) (K.curve l)
        (B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)) := by
  apply (H v.1).injective
  rw [Homeomorph.apply_symm_apply,chord _ _ (Ioo_subset_Icc_self (raw v).1)]
  change B.chart.symm (v.2.val,B.bumpedReturnMovie l r k ε ζ v)=_
  rw [unrepaired,←(raw v).2,B.chart.symm_apply_apply]

theorem repairPoint_inner_face_raw
    (B : LateralGraphBox K i) (l r k ε ζ : ℝ) (ζpos : 0<ζ)
    (F : Space → Space) (v : Time × Time)
    (small : |B.observation (F (B.repairPoint l r k ε ζ v))-
      B.observation (B.repairPoint l r k ε ζ v)| < (B.R-B.L)*ζ/4)
    (face : B.observation (F (B.repairPoint l r k ε ζ v))=B.L+(B.R-B.L)*(ζ/2) ∨
      B.observation (F (B.repairPoint l r k ε ζ v))=B.L+(B.R-B.L)*(1-ζ/2)) :
    B.bumpedReturnMovie l r k ε ζ v=B.returnMovie l r v := by
  apply B.bumped_collar
  rw [B.repairPoint_coordinate] at small
  rcases face with face|face
  · left
    rw [face] at small
    have h := (abs_lt.mp small).1
    nlinarith [B.gap,mul_pos (sub_pos.mpr B.gap) ζpos]
  · right
    rw [face] at small
    have h := (abs_lt.mp small).2
    nlinarith [B.gap,mul_pos (sub_pos.mpr B.gap) ζpos]

theorem repairPoint_covers_inner_slab
    (B : LateralGraphBox K i) (l r k ε ζ : ℝ) (ζpos : 0<ζ)
    (F : Space → Space) (u : Time)
    (small : ∀ z : Time, |B.observation (F (B.repairPoint l r k ε ζ (u,z)))-
      B.observation (B.repairPoint l r k ε ζ (u,z))| < (B.R-B.L)*ζ/4) :
    B.observation (F (B.repairPoint l r k ε ζ (u,0)))≤B.L+(B.R-B.L)*(ζ/2) ∧
      B.L+(B.R-B.L)*(1-ζ/2)≤B.observation (F (B.repairPoint l r k ε ζ (u,1))) := by
  have low := small 0
  have high := small 1
  rw [B.repairPoint_coordinate] at low high
  simp only [Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one,add_zero] at low high
  have gap := mul_pos (sub_pos.mpr B.gap) ζpos
  constructor
  · linarith [(abs_lt.mp low).2]
  · linarith [(abs_lt.mp high).1]

theorem return_point_of_coordinate
    (B : LateralGraphBox K i) {a l f X : ℝ}
    (anchor : K.curve a=0) (nonzero : B.front l≠0)
    (coord : B.observation (edge (K.curve a) (K.curve l) f)=X) :
    edge (K.curve a) (K.curve l) f=(X/B.front l) • K.curve l := by
  have point : edge (K.curve a) (K.curve l) f=f • K.curve l := by
    simp [edge,anchor]
  have fc : f*B.front l=X := by
    rw [point,map_smul] at coord
    exact coord
  have label : f=X/B.front l := (eq_div_iff nonzero).mpr fc
  rw [point,label]

end LateralGraphBox
end
end Trefoil.Cone
