import TrexagonCompat
import StandardTorusAngles
import StandardTorusMatching
import StandardTorusProfiles

namespace Trefoil.Diagram.StandardMatch
open Set Real OneHole.Extraction.SideDiagram
noncomputable section

noncomputable def undoRay (t : ℝ) := unalignCentered (cos (2*t),sin (2*t))

noncomputable def sheetPoint (g : Plane → ℝ) (t : ℝ) : Plane := (g (undoRay t))⁻¹ • undoRay t

private theorem undoRay_ne (t : ℝ) : undoRay t ≠ 0 := by
  apply unalign_nonzero
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  change cos (2*t)=0 at a
  change sin (2*t)=0 at b
  have h := cos_sq_add_sin_sq (2*t)
  simp [a,b] at h

private theorem aligned_xy {q : Plane} (nq : q ≠ 0) :
    ((alignCentered q).1 / alignedLength q)^2 + ((alignCentered q).2 / alignedLength q)^2 = 1 := by
  have pn := (alignedLength_pos nq).ne'
  field_simp [pn]
  nlinarith only [alignedLength_sq q]

private theorem undo_eq {q : Plane} {t : ℝ} (nq : q ≠ 0)
    (x : cos (2*t)=(alignCentered q).1/alignedLength q)
    (y : sin (2*t)=(alignCentered q).2/alignedLength q) :
    undoRay t=(alignedLength q)⁻¹ • q := by
  have e : (cos (2*t),sin (2*t)) = (alignedLength q)⁻¹ • alignCentered q := by
    apply Prod.ext <;> simp [x,y,div_eq_inv_mul]
  unfold undoRay; rw [e,unalign_smul,unalign_align]

private theorem sheetPoint_eq {g : Plane → ℝ} {q : Plane}
    (gauge : g q=1) (nq : q ≠ 0)
    (hom : ∀ y : Plane, ∀ u ≥ (0:ℝ), g (u • y) = u*g y)
    {t : ℝ} (x : cos (2*t)=(alignCentered q).1/alignedLength q)
    (y : sin (2*t)=(alignCentered q).2/alignedLength q) : sheetPoint g t=q := by
  have e := undo_eq nq x y
  have p := alignedLength_pos nq
  simp [sheetPoint,e,hom _ _ (inv_nonneg.mpr p.le),gauge,smul_smul,p.ne']

theorem triangle_angles (q : Plane) (gauge : triangleGauge q=1) :
    (q.1≤q.2 → ∃ t, 0≤cos t ∧ 0≤sin t ∧ sheetPoint triangleGauge t=q) ∧
    (q.2≤q.1 → ∃ t, 0≤cos t ∧ sin t≤0 ∧ sheetPoint triangleGauge t=q) := by
  have nq : q≠0 := by rintro rfl; norm_num [triangleGauge] at gauge
  have pos := alignedLength_pos nq
  have e := aligned_xy nq
  have hom (p : Plane) (r : ℝ) (hr : 0≤r) := (gauges_smul p hr).1
  constructor <;> intro side
  · have h : 0≤(alignCentered q).2/alignedLength q :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr side)) pos.le
    obtain ⟨t,x,y,c,s⟩ := angle_upper_triangle e h
    exact ⟨t,c,s,sheetPoint_eq gauge nq hom x y⟩
  · have h : (alignCentered q).2/alignedLength q≤0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr side)) pos.le
    obtain ⟨t,x,y,c,s⟩ := angle_lower_triangle e h
    exact ⟨t,c,s,sheetPoint_eq gauge nq hom x y⟩

theorem pentagon_angles (q : Plane) (gauge : pentagonGauge q=1) :
    (q.1≤q.2 → ∃ t, cos t≤0 ∧ sin t≤0 ∧ sheetPoint pentagonGauge t=q) ∧
    (q.2≤q.1 → ∃ t, cos t≤0 ∧ 0≤sin t ∧ sheetPoint pentagonGauge t=q) := by
  have nq : q≠0 := by rintro rfl; norm_num [pentagonGauge] at gauge
  have pos := alignedLength_pos nq
  have e := aligned_xy nq
  have hom (p : Plane) (r : ℝ) (hr : 0≤r) := (gauges_smul p hr).2
  constructor <;> intro side
  · have h : 0≤(alignCentered q).2/alignedLength q :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr side)) pos.le
    obtain ⟨t,x,y,c,s⟩ := angle_upper_pentagon e h
    exact ⟨t,c,s,sheetPoint_eq gauge nq hom x y⟩
  · have h : (alignCentered q).2/alignedLength q≤0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr side)) pos.le
    obtain ⟨t,x,y,c,s⟩ := angle_lower_pentagon e h
    exact ⟨t,c,s,sheetPoint_eq gauge nq hom x y⟩

theorem sheet_gauge (t : ℝ) :
    triangleGauge (sheetPoint triangleGauge t)=1 ∧ pentagonGauge (sheetPoint pentagonGauge t)=1 := by
  obtain ⟨ht,hp⟩ := gauges_pos (undoRay_ne t)
  unfold sheetPoint
  rw [(gauges_smul _ (inv_nonneg.mpr ht.le)).1,(gauges_smul _ (inv_nonneg.mpr hp.le)).2]
  simp [ht.ne',hp.ne']

private theorem sheet_side {g : Plane → ℝ} {t : ℝ} (pg : 0<g (undoRay t)) :
    (0 ≤ sin (2*t) ↔ (sheetPoint g t).1 ≤ (sheetPoint g t).2) ∧
    (sin (2*t) ≤ 0 ↔ (sheetPoint g t).2 ≤ (sheetPoint g t).1) := by
  have key := congrArg Prod.snd (align_unalign (cos (2*t),sin (2*t)))
  change 85*√3*((undoRay t).2-(undoRay t).1)=sin (2*t) at key
  have v : 0 < (85:ℝ)*√3 := by positivity
  change (_ ↔ (g (undoRay t))⁻¹*(undoRay t).1≤(g (undoRay t))⁻¹*(undoRay t).2) ∧
    (_ ↔ (g (undoRay t))⁻¹*(undoRay t).2≤(g (undoRay t))⁻¹*(undoRay t).1)
  rw [mul_le_mul_iff_right₀ (inv_pos.mpr pg),mul_le_mul_iff_right₀ (inv_pos.mpr pg),←key,
    mul_nonneg_iff_of_pos_left v,sub_nonneg]
  refine ⟨Iff.rfl,?_⟩
  constructor
  · intro h; by_contra! hpos
    exact (not_lt.mpr h) (mul_pos v (sub_pos.mpr hpos))
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos v.le (sub_nonpos.mpr h)

theorem sheet_sides (t : ℝ) :
    (0≤sin (2*t) ↔ (sheetPoint triangleGauge t).1≤(sheetPoint triangleGauge t).2) ∧
    (sin (2*t)≤0 ↔ (sheetPoint triangleGauge t).2≤(sheetPoint triangleGauge t).1) ∧
    (0≤sin (2*t) ↔ (sheetPoint pentagonGauge t).1≤(sheetPoint pentagonGauge t).2) ∧
    (sin (2*t)≤0 ↔ (sheetPoint pentagonGauge t).2≤(sheetPoint pentagonGauge t).1) := by
  obtain ⟨ht,hp⟩ := gauges_pos (undoRay_ne t)
  exact ⟨(sheet_side ht).1,(sheet_side ht).2,sheet_side hp⟩
end
end Trefoil.Diagram.StandardMatch
