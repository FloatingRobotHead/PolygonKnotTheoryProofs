import TrexagonCompat
import NondevelopableBoundaryCollar
import Mathlib.Analysis.Normed.Group.Uniform

namespace Trefoil.Nondevelopable
open Set Metric
open scoped Topology NNReal
noncomputable section

def diskCutoff (r : ℝ) (x : ℂ) : ℝ := max (r-‖x‖) 0/r

theorem diskCutoff_bounds {r : ℝ} (rp : 0<r) (x : ℂ) :
    diskCutoff r x∈Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (le_max_right ..) rp.le,?_⟩
  rw [diskCutoff,div_le_one rp]
  exact max_le (by linarith [norm_nonneg x]) rp.le

theorem diskCutoff_distance {r : ℝ} (rp : 0<r) (x y : ℂ) :
    dist (diskCutoff r x) (diskCutoff r y) ≤ r⁻¹*dist x y := by
  have lip : LipschitzWith 1 (fun x : ℂ => max (r-‖x‖) 0) := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    simpa only [dist_eq_norm] using! abs_norm_sub_norm_le x y
  have h := lip.dist_le_mul x y
  simp only [NNReal.coe_one,one_mul] at h
  calc
    dist (diskCutoff r x) (diskCutoff r y) =
        dist (max (r-‖x‖) 0) (max (r-‖y‖) 0)/r := by
      simp only [diskCutoff,Real.dist_eq,←sub_div,abs_div,abs_of_pos rp]
    _ ≤ dist x y/r := div_le_div_of_nonneg_right h rp.le
    _ = r⁻¹*dist x y := by ring

def boundaryCollarShift (χ : C(ℝ,ℝ)) (r : ℝ) (Q : ℂ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (0,(χ x.1*diskCutoff r x.2) • Q)

theorem boundaryCollarShift_distance
    (χ : C(ℝ,ℝ)) (cutoff : ∀ z, χ z∈Icc (0:ℝ) 1)
    {B : ℝ≥0} (lip : LipschitzWith B χ) {r : ℝ} (rp : 0<r)
    (Q : ℂ) (x y : ℝ × ℂ) :
    dist (boundaryCollarShift χ r Q x) (boundaryCollarShift χ r Q y) ≤
      (((B:ℝ)+r⁻¹)*‖Q‖)*dist x y := by
  have scalar : dist (χ x.1*diskCutoff r x.2) (χ y.1*diskCutoff r y.2) ≤
      ((B:ℝ)+r⁻¹)*dist x y := by
    have split : χ x.1*diskCutoff r x.2-χ y.1*diskCutoff r y.2 =
        χ x.1*(diskCutoff r x.2-diskCutoff r y.2)+
        (χ x.1-χ y.1)*diskCutoff r y.2 := by ring
    rw [Real.dist_eq,split]
    calc
      |χ x.1*(diskCutoff r x.2-diskCutoff r y.2)+
          (χ x.1-χ y.1)*diskCutoff r y.2| ≤
          |χ x.1*(diskCutoff r x.2-diskCutoff r y.2)|+
          |(χ x.1-χ y.1)*diskCutoff r y.2| := abs_add_le ..
      _ = χ x.1*dist (diskCutoff r x.2) (diskCutoff r y.2)+
          dist (χ x.1) (χ y.1)*diskCutoff r y.2 := by
        rw [abs_mul,abs_mul,abs_of_nonneg (cutoff x.1).1,
          abs_of_nonneg (diskCutoff_bounds rp y.2).1,Real.dist_eq,Real.dist_eq]
      _ ≤ dist (diskCutoff r x.2) (diskCutoff r y.2)+dist (χ x.1) (χ y.1) :=
        add_le_add (mul_le_of_le_one_left dist_nonneg (cutoff x.1).2)
          (mul_le_of_le_one_right dist_nonneg (diskCutoff_bounds rp y.2).2)
      _ ≤ r⁻¹*dist x.2 y.2+(B:ℝ)*dist x.1 y.1 :=
        add_le_add (diskCutoff_distance rp _ _) (lip.dist_le_mul _ _)
      _ ≤ r⁻¹*dist x y+(B:ℝ)*dist x y := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (by rw [Prod.dist_eq]; exact le_max_right _ _) (inv_nonneg.mpr rp.le)
        · exact mul_le_mul_of_nonneg_left
            (by rw [Prod.dist_eq]; exact le_max_left _ _) B.property
      _ = ((B:ℝ)+r⁻¹)*dist x y := by ring
  rw [boundaryCollarShift,boundaryCollarShift,Prod.dist_eq,dist_self,
    max_eq_right dist_nonneg,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,
    ←Real.dist_eq]
  exact (mul_le_mul_of_nonneg_right scalar (norm_nonneg Q)).trans_eq (by ring)

theorem boundaryCollarShift_lipschitz
    (χ : C(ℝ,ℝ)) (cutoff : ∀ z, χ z∈Icc (0:ℝ) 1)
    {B : ℝ≥0} (lip : LipschitzWith B χ) {r : ℝ} (rp : 0<r) (Q : ℂ) :
    LipschitzWith ((B+(Real.toNNReal r)⁻¹)*‖Q‖₊) (boundaryCollarShift χ r Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.coe_toNNReal _ rp.le] using! boundaryCollarShift_distance χ cutoff lip rp Q x y

theorem inverse_displacement_lipschitz
    {E : Type*} [NormedAddCommGroup E]
    (H : E ≃ₜ E) {c : ℝ≥0} (small : c<1)
    (lip : LipschitzWith c (fun x => H x-x)) :
    LipschitzWith (c*(1-c)⁻¹) (fun x => H.symm x-x) := by
  have anti : AntilipschitzWith ((1-c)⁻¹) H := by
    have h := (AntilipschitzWith.id (α:=E)).add_sub_lipschitzWith lip (by simpa using! small)
    simpa using! h
  have inverse : LipschitzWith ((1-c)⁻¹) H.symm :=
    anti.to_rightInverse H.apply_symm_apply
  have composed := (lip.comp inverse).neg
  convert! composed using 1
  funext x
  simp

theorem residual_edge_displacement_bounds
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    (H : E ≃ₜ E) {c L b : ℝ≥0} (small : c<1)
    (collar : LipschitzWith c (fun x => H x-x))
    {u a : ℝ} (collar_bound : ∀ x, ‖H x-x‖≤u)
    (f g : X → E) (base : LipschitzWith L f)
    (variation : LipschitzWith b (fun x => g x-f x))
    (value : ∀ x, ‖g x-f x‖≤a) :
    (∀ x, ‖H.symm (g x)-f x‖≤u+a) ∧
      LipschitzWith ((c*(1-c)⁻¹)*(L+b)+b) (fun x => H.symm (g x)-f x) := by
  have inverse_bound (x : E) : ‖H.symm x-x‖≤u := by
    have h := collar_bound (H.symm x)
    rw [H.apply_symm_apply] at h
    simpa only [norm_sub_rev] using! h
  have target : LipschitzWith (L+b) g := by
    convert! base.add variation using 1
    funext x
    abel
  have inverse := inverse_displacement_lipschitz H small collar
  constructor
  · intro x
    calc
      ‖H.symm (g x)-f x‖ = ‖(H.symm (g x)-g x)+(g x-f x)‖ := by congr 1; abel
      _ ≤ ‖H.symm (g x)-g x‖+‖g x-f x‖ := norm_add_le ..
      _ ≤ u+a := add_le_add (inverse_bound _) (value x)
  · convert! (inverse.comp target).add variation using 1
    funext x
    simp only [Function.comp_apply]
    abel

end
end Trefoil.Nondevelopable
