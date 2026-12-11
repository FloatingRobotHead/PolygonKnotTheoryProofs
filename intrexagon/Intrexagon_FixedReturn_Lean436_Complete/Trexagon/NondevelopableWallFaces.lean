import TrexagonCompat
import NondevelopableWallMetric
import NondevelopableComparisonSpatial
import NondevelopableCylinderGluing
import GraphFaceMetric

namespace Trefoil.Nondevelopable
open Set Filter Metric GraphMetric CylinderGluing
open scoped Topology
noncomputable section

namespace RulingFrame
open private coord_axes hit_deriv from RulingWallFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

noncomputable def longitudinal (m : ℝ) : Space →L[ℝ] ℝ := F.coord 0+m • F.coord 1

theorem longitudinal_axis (m : ℝ) : F.longitudinal m (K.curve d-K.curve a)=1 := by
  change F.coord 0 (K.curve d-K.curve a)+m*F.coord 1 (K.curve d-K.curve a)=1
  rw [show F.coord 0 (K.curve d-K.curve a)=1 from by simpa using! coord_axes F 0 0,
    show F.coord 1 (K.curve d-K.curve a)=0 from by simpa using! coord_axes F 1 0]
  ring

theorem site_derivative (i : Fin 3) (s : ℝ) :
    deriv (F.site i) s=F.coord i (deriv K.curve s) := by
  have h := (F.coord i).hasFDerivAt.comp_hasDerivAt s
    ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const (K.curve a))
  exact h.deriv

theorem comparison_longitudinal (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0) (X : Space) :
    F.longitudinal m X=F.longitudinal m (K.curve a)+p+
      r*(2*(F.comparisonChart m p r l e rn ln en X).1-1) := by
  rw [comparisonChart_apply]
  change F.coord 0 X+m*F.coord 1 X =
    (F.coord 0 (K.curve a)+m*F.coord 1 (K.curve a))+p+
      r*(2*((((F.coord 0 (X-K.curve a)+m*F.coord 1 (X-K.curve a)-p)/r+1)/2))-1)
  rw [map_sub,map_sub]
  field_simp <;> ring
theorem comparison_cylinder_compact (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0) :
    IsCompact (closedCylinder (F.comparisonChart m p r l e rn ln en).symm 0 1) :=
  (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).image
    (F.comparisonChart m p r l e rn ln en).symm.continuous

theorem comparison_cylinder_slab (m p r l e : ℝ)
    (rp : 0<r) (ln : l≠0) (en : e≠0) {X : Space}
    (inside : X∈closedCylinder (F.comparisonChart m p r l e rp.ne' ln en).symm 0 1) :
    F.longitudinal m (K.curve a)+p-r ≤ F.longitudinal m X ∧
      F.longitudinal m X ≤ F.longitudinal m (K.curve a)+p+r := by
  obtain ⟨w,hw,rfl⟩ := inside
  rw [F.comparison_longitudinal m p r l e rp.ne' ln en
      ((F.comparisonChart m p r l e rp.ne' ln en).symm w),
    Homeomorph.apply_symm_apply]
  constructor <;> nlinarith [mul_nonneg rp.le hw.1.1,
    mul_nonneg rp.le (sub_nonneg.mpr hw.1.2)]

theorem comparison_cylinders_faceMetric {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → ℝ → Space) (v : ι → Time → Space)
    (der : ∀ i (s : Time), HasStrictDerivAt (f i) (v i s) (s:ℝ))
    (m p r l e : κ → ℝ) (rp : ∀ k, 0<r k)
    (ln : ∀ k, l k≠0) (en : ∀ k, e k≠0)
    (positive : ∀ i k (s : Time),
      f i s∈closedCylinder
        (F.comparisonChart (m k) (p k) (r k) (l k) (e k) (rp k).ne' (ln k) (en k)).symm 0 1 →
      0<F.longitudinal (m k) (v i s))
    (incidence : ∀ i k (s : Time),
      f i s∈closedCylinder
        (F.comparisonChart (m k) (p k) (r k) (l k) (e k) (rp k).ne' (ln k) (en k)).symm 0 1 →
      (s=0 ∧ (F.comparisonChart (m k) (p k) (r k) (l k) (e k)
        (rp k).ne' (ln k) (en k) (f i s)).1=1) ∨
      (s=1 ∧ (F.comparisonChart (m k) (p k) (r k) (l k) (e k)
        (rp k).ne' (ln k) (en k) (f i s)).1=0)) :
    FaceMetric (fun i (s : Time) => f i s)
      (fun k => closedCylinder
        (F.comparisonChart (m k) (p k) (r k) (l k) (e k) (rp k).ne' (ln k) (en k)).symm 0 1) := by
  apply faceMetric_of_outward_supporting_planes f v der _
    (fun k => F.comparison_cylinder_compact (m k) (p k) (r k) (l k) (e k)
      (rp k).ne' (ln k) (en k))
  intro i k s hs
  have velocity := positive i k s hs
  rcases incidence i k s hs with ⟨at_zero,height⟩ | ⟨at_one,height⟩
  · refine ⟨F.longitudinal (m k),?_,Or.inl ⟨at_zero,velocity⟩⟩
    intro X hX
    have bound := (F.comparison_cylinder_slab (m k) (p k) (r k) (l k) (e k)
      (rp k) (ln k) (en k) hX).2
    have value := F.comparison_longitudinal (m k) (p k) (r k) (l k) (e k)
      (rp k).ne' (ln k) (en k) (f i s)
    rw [height] at value
    linarith
  · refine ⟨-F.longitudinal (m k),?_,Or.inr ⟨at_one,?_⟩⟩
    · intro X hX
      have bound := (F.comparison_cylinder_slab (m k) (p k) (r k) (l k) (e k)
        (rp k) (ln k) (en k) hX).1
      have value := F.comparison_longitudinal (m k) (p k) (r k) (l k) (e k)
        (rp k).ne' (ln k) (en k) (f i s)
      rw [height] at value
      change -F.longitudinal (m k) X ≤ -F.longitudinal (m k) (f i s)
      linarith
    · change -F.longitudinal (m k) (v i s)<0
      linarith

end RulingFrame

namespace WallData
open private hit_deriv from RulingWallFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem longitudinal_positive_near_site {j : ℝ} (hit : j∈OneHole.Extraction.physicalSites K a d) :
    let m := (1-deriv (F.toRulingFrame.site 0) j)/F.speed j
    ∀ᶠ s in 𝓝 j, 0<F.toRulingFrame.longitudinal m (deriv K.curve s) := by
  dsimp only
  let m := (1-deriv (F.toRulingFrame.site 0) j)/F.speed j
  have hat : F.toRulingFrame.longitudinal m (deriv K.curve j)=1 := by
    change F.toRulingFrame.coord 0 (deriv K.curve j)+
      m*F.toRulingFrame.coord 1 (deriv K.curve j)=1
    rw [←F.toRulingFrame.site_derivative,←F.toRulingFrame.site_derivative]
    obtain ⟨v,tan⟩ := F.tangent j hit
    have y : deriv (F.toRulingFrame.site 1) j=F.speed j := by
      simpa using! hit_deriv F.toRulingFrame tan (1:Fin 3)
    rw [y]
    dsimp [m]
    field_simp [F.nonzero j hit] <;> ring
  have cont : Continuous (fun s => F.toRulingFrame.longitudinal m (deriv K.curve s)) :=
    (F.toRulingFrame.longitudinal m).continuous.comp
      ((K.analytic.contDiff (n:=1)).continuous_deriv le_rfl)
  have hp : 0<F.toRulingFrame.longitudinal m (deriv K.curve j) := by rw [hat]; norm_num
  exact cont.continuousAt.eventually (Ioi_mem_nhds hp)

noncomputable def exteriorPiece {ι κ : Type*} (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ)
    (i : ι ⊕ κ) (s : ℝ) : Space :=
  Sum.elim (fun i => sourceEdge K (S i) s) (fun j => F.chordPiece (R j) s) i

noncomputable def exteriorVelocity (_F : WallData K a d) {ι κ : Type*} (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ)
    (i : ι ⊕ κ) (s : Time) : Space :=
  Sum.elim (fun i => sourceEdgeDerivative K (S i) s)
    (fun j => ((R j).2-(R j).1) • (K.curve d-K.curve a)) i

theorem exteriorPiece_strict_derivative {ι κ : Type*}
    (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ) (i : ι ⊕ κ) (s : Time) :
    HasStrictDerivAt (F.exteriorPiece S R i) (F.exteriorVelocity S R i s) (s:ℝ) := by
  cases i with
  | inl i => exact sourcePiece_strict_derivative (S i) s
  | inr j => exact F.chordPiece_strict_derivative (R j) s

theorem exterior_comparison_faceMetric {ι κ ν : Type*}
    [Finite ι] [Finite κ] [Finite ν]
    (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ)
    (source_order : ∀ i, (S i).1<(S i).2)
    (return_order : ∀ j, (R j).1<(R j).2)
    (m p r l e : ν → ℝ) (rp : ∀ k, 0<r k)
    (ln : ∀ k, l k≠0) (en : ∀ k, e k≠0)
    (source_positive : ∀ i k (s : Time),
      sourceEdge K (S i) s∈closedCylinder
        (F.toRulingFrame.comparisonChart (m k) (p k) (r k) (l k) (e k)
          (rp k).ne' (ln k) (en k)).symm 0 1 →
      0<F.toRulingFrame.longitudinal (m k)
        (deriv K.curve ((S i).1+(s:ℝ)*((S i).2-(S i).1))))
    (incidence : ∀ i k (s : Time),
      F.exteriorPiece S R i s∈closedCylinder
        (F.toRulingFrame.comparisonChart (m k) (p k) (r k) (l k) (e k)
          (rp k).ne' (ln k) (en k)).symm 0 1 →
      (s=0 ∧ (F.toRulingFrame.comparisonChart (m k) (p k) (r k) (l k) (e k)
        (rp k).ne' (ln k) (en k) (F.exteriorPiece S R i s)).1=1) ∨
      (s=1 ∧ (F.toRulingFrame.comparisonChart (m k) (p k) (r k) (l k) (e k)
        (rp k).ne' (ln k) (en k) (F.exteriorPiece S R i s)).1=0)) :
    FaceMetric (fun i (s : Time) => F.exteriorPiece S R i s)
      (fun k => closedCylinder
        (F.toRulingFrame.comparisonChart (m k) (p k) (r k) (l k) (e k)
          (rp k).ne' (ln k) (en k)).symm 0 1) := by
  apply F.toRulingFrame.comparison_cylinders_faceMetric
    (F.exteriorPiece S R) (F.exteriorVelocity S R)
    (F.exteriorPiece_strict_derivative S R) m p r l e rp ln en _ incidence
  intro i k s inside
  cases i with
  | inl i =>
    change 0<F.toRulingFrame.longitudinal (m k)
      (((S i).2-(S i).1) • deriv K.curve ((S i).1+(s:ℝ)*((S i).2-(S i).1)))
    rw [map_smul,smul_eq_mul]
    exact mul_pos (sub_pos.mpr (source_order i)) (source_positive i k s inside)
  | inr j =>
    change 0<F.toRulingFrame.longitudinal (m k)
      (((R j).2-(R j).1) • (K.curve d-K.curve a))
    rw [map_smul,F.toRulingFrame.longitudinal_axis,smul_eq_mul,mul_one]
    exact sub_pos.mpr (return_order j)

end WallData
end
end Trefoil.Nondevelopable
