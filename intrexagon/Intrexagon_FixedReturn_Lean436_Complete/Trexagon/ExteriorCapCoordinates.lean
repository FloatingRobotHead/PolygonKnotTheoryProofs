import TrexagonCompat
import MarkedExteriorDisk
import Trefoil.B07FiniteFilling

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev SquareDisk := closedBall (0 : Plane) 1
noncomputable def width (d : ℝ) := 1/2 + d

noncomputable def cylinderChart {d : ℝ} (hd : 0 < d) : XYZ ≃ₜ XYZ where
  toFun p := (1/2 + p.1,1/2 + width d*p.2.1,d*p.2.2)
  invFun p := (p.1-1/2,(p.2.1-1/2)/width d,p.2.2/d)
  left_inv := by
    rintro ⟨x,y,z⟩
    have hw : width d ≠ 0 := by unfold width; linarith
    simp [hw,hd.ne']
  right_inv := by
    rintro ⟨x,y,z⟩
    have hw : width d ≠ 0 := by unfold width; linarith
    apply Prod.ext
    · dsimp; ring
    · apply Prod.ext <;> dsimp <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def sectionWall : Set XYZ := {p | p.1=0 ∧ ‖p.2‖=1}
noncomputable def cylinder (a : ℝ) : Set XYZ := {p | |p.1| ≤ a ∧ ‖p.2‖ ≤ 1}

private theorem plane_bound {v : Plane} : ‖v‖ ≤ 1 ↔ |v.1| ≤ 1 ∧ |v.2| ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]; rfl

private theorem plane_strict {v : Plane} : ‖v‖ < 1 ↔ |v.1| < 1 ∧ |v.2| < 1 := by
  rw [Prod.norm_def,max_lt_iff]; rfl

theorem chart_box {d : ℝ} (hd : 0 < d) (p : XYZ) :
    cylinderChart hd p ∈ box d ↔ p ∈ cylinder (width d) := by
  have w : 0 < width d := by unfold width; linarith
  change ((-d ≤ 1/2+p.1 ∧ 1/2+p.1 ≤ 1+d) ∧
    (-d ≤ 1/2+width d*p.2.1 ∧ 1/2+width d*p.2.1 ≤ 1+d) ∧
    (-d ≤ d*p.2.2 ∧ d*p.2.2 ≤ d)) ↔ |p.1| ≤ width d ∧ ‖p.2‖ ≤ 1
  rw [plane_bound]
  simp only [abs_le]
  have l (y : ℝ) : -d ≤ 1/2+width d*y ↔ -1 ≤ y := by
    conv_rhs => rw [←mul_le_mul_iff_of_pos_left w]
    unfold width; constructor <;> intro h <;> linarith
  have r (y : ℝ) : 1/2+width d*y ≤ 1+d ↔ y ≤ 1 := by
    conv_rhs => rw [←mul_le_mul_iff_of_pos_left w]
    unfold width; constructor <;> intro h <;> linarith
  have zl : -d ≤ d*p.2.2 ↔ -1 ≤ p.2.2 := by
    conv_rhs => rw [←mul_le_mul_iff_of_pos_left hd]
    simp
  have zr : d*p.2.2 ≤ d ↔ p.2.2 ≤ 1 := by
    conv_rhs => rw [←mul_le_mul_iff_of_pos_left hd]
    simp
  rw [l,r,zl,zr]
  unfold width
  constructor <;> rintro ⟨⟨a,b⟩,h⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h⟩

theorem chart_rim {d : ℝ} (hd : 0 < d) (p : XYZ) :
    cylinderChart hd p ∈ rim d ↔ p ∈ sectionWall := by
  have w : 0 < width d := by unfold width; linarith
  have inner : cylinderChart hd p ∈ inside d ↔ |p.1| < width d ∧ ‖p.2‖ < 1 := by
    change ((-d < 1/2+p.1 ∧ 1/2+p.1 < 1+d) ∧
      (-d < 1/2+width d*p.2.1 ∧ 1/2+width d*p.2.1 < 1+d) ∧
      (-d < d*p.2.2 ∧ d*p.2.2 < d)) ↔ _
    rw [plane_strict]; simp only [abs_lt]
    have l (y : ℝ) : -d < 1/2+width d*y ↔ -1 < y := by
      conv_rhs => rw [←mul_lt_mul_iff_of_pos_left w]
      unfold width; constructor <;> intro h <;> linarith
    have r (y : ℝ) : 1/2+width d*y < 1+d ↔ y < 1 := by
      conv_rhs => rw [←mul_lt_mul_iff_of_pos_left w]
      unfold width; constructor <;> intro h <;> linarith
    have zl : -d < d*p.2.2 ↔ -1 < p.2.2 := by
      conv_rhs => rw [←mul_lt_mul_iff_of_pos_left hd]
      simp
    have zr : d*p.2.2 < d ↔ p.2.2 < 1 := by
      conv_rhs => rw [←mul_lt_mul_iff_of_pos_left hd]
      simp
    rw [l,r,zl,zr]
    unfold width
    constructor <;> rintro ⟨⟨a,b⟩,h⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
  change (cylinderChart hd p ∈ frontier (box d) ∧ (1/2:ℝ)+p.1=1/2) ↔ _
  rw [wall_iff,chart_box,inner]
  change ((|p.1| ≤ width d ∧ ‖p.2‖ ≤ 1) ∧ ¬ (|p.1| < width d ∧ ‖p.2‖ < 1)) ∧
    (1/2:ℝ)+p.1=1/2 ↔ p.1=0 ∧ ‖p.2‖=1
  constructor
  · rintro ⟨⟨⟨_,b⟩,off⟩,hx⟩
    have x : p.1=0 := by linarith
    exact ⟨x,le_antisymm b (le_of_not_gt (fun h => off ⟨by simpa [x] using! w,h⟩))⟩
  · rintro ⟨x,h⟩
    simp [x,h,w.le]

noncomputable def capDepth (r : ℝ) := min 1 (2*(1-r))
noncomputable def capScale (R r : ℝ) := (1+(R-1)*capDepth r) / max (1/2) r
noncomputable def capSurface (L R : ℝ) (u : SquareDisk) : XYZ :=
  (-L*capDepth ‖u.val‖,capScale R ‖u.val‖ • u.val)

private theorem depth_range (u : SquareDisk) : 0 ≤ capDepth ‖u.val‖ ∧ capDepth ‖u.val‖ ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp u.property
  exact ⟨le_min zero_le_one (by linarith),min_le_left _ _⟩

private theorem scale_pos {R : ℝ} (hr : 1 < R) (u : SquareDisk) : 0 < capScale R ‖u.val‖ :=
  div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (depth_range u).1])
    (lt_of_lt_of_le (by norm_num) (le_max_left (1/2:ℝ) _))

theorem cap_front {L R : ℝ} {u : SquareDisk} (h : ‖u.val‖ ≤ 1/2) :
    capSurface L R u = (-L,(2*R) • u.val) := by
  have dep : capDepth ‖u.val‖ = 1 := min_eq_left (by linarith)
  unfold capSurface capScale
  rw [dep,max_eq_left h]
  congr 1 <;> ring_nf

theorem cap_side {L R : ℝ} (hr : 1 < R) {u : SquareDisk} (h : 1/2 ≤ ‖u.val‖) :
    (capSurface L R u).1 = -L*(2*(1-‖u.val‖)) ∧
    ‖(capSurface L R u).2‖ = 1+(R-1)*(2*(1-‖u.val‖)) := by
  have dep : capDepth ‖u.val‖ = 2*(1-‖u.val‖) := min_eq_right (by linarith)
  refine ⟨by simp [capSurface,dep],?_⟩
  change ‖capScale R ‖u.val‖ • u.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg (scale_pos hr u).le,capScale,dep,max_eq_right h,
    div_mul_cancel₀ _ (by linarith)]

theorem cap_embedding {L R : ℝ} (hl : 0 < L) (hr : 1 < R) : IsEmbedding (capSurface L R) := by
  have ct : Continuous (capSurface L R) := by
    unfold capSurface capScale capDepth
    fun_prop (disch := intro x; positivity)
  apply (ct.isClosedEmbedding ?_).isEmbedding
  intro u v eq
  have a : capDepth ‖u.val‖ = capDepth ‖v.val‖ := mul_left_cancel₀ (neg_ne_zero.mpr hl.ne') (congrArg Prod.fst eq)
  have b := congrArg Prod.snd eq
  have same : capScale R ‖u.val‖ = capScale R ‖v.val‖ := by
    by_cases small : ‖u.val‖ ≤ 1/2
    · have au : capDepth ‖u.val‖ = 1 := min_eq_left (by linarith)
      have lower := min_le_right (1:ℝ) (2*(1-‖v.val‖))
      change capDepth ‖v.val‖ ≤ _ at lower
      rw [←a,au] at lower
      unfold capScale
      rw [←a,max_eq_left small,max_eq_left (show ‖v.val‖ ≤ 1/2 by linarith)]
    · have au : capDepth ‖u.val‖ = 2*(1-‖u.val‖) := min_eq_right (by linarith)
      have big : 1/2 < ‖v.val‖ := by
        by_contra h
        have hv := le_of_not_gt h
        rw [show capDepth ‖v.val‖ = 1 from min_eq_left (by linarith),au] at a
        linarith
      rw [au,show capDepth ‖v.val‖ = 2*(1-‖v.val‖) from min_eq_right (by linarith)] at a
      rw [show ‖u.val‖=‖v.val‖ by linarith]
  change capScale R ‖u.val‖ • u.val = capScale R ‖v.val‖ • v.val at b
  rw [←same] at b
  exact Subtype.ext ((smul_right_injective _ (scale_pos hr u).ne') b)

theorem cap_on_boundary {L R : ℝ} {u : SquareDisk} (h : ‖u.val‖=1) :
    capSurface L R u = (0,u.val) := by simp [capSurface,capScale,capDepth,h]; norm_num

theorem cap_meets_cylinder {L R a : ℝ} (ha : 0 < a) (hl : a < L) (hr : 1 < R) :
    range (capSurface L R) ∩ cylinder a = sectionWall := by
  ext p
  constructor
  · rintro ⟨⟨u,rfl⟩,lon,trans⟩
    rcases le_total ‖u.val‖ (1/2) with h|h
    · rw [cap_front h] at lon
      change |-L| ≤ a at lon
      rw [abs_neg,abs_of_nonneg (ha.trans hl).le] at lon
      linarith
    · have info := cap_side (L:=L) hr h
      rw [info.2] at trans
      have b := mem_closedBall_zero_iff.mp u.property
      have eq : ‖u.val‖=1 := by
        by_contra ne
        have hpos := mul_pos (sub_pos.mpr hr) (sub_pos.mpr (lt_of_le_of_ne b ne))
        nlinarith
      rw [cap_on_boundary eq]
      exact ⟨rfl,eq⟩
  · rintro ⟨x,h⟩
    let u : SquareDisk := ⟨p.2,mem_closedBall_zero_iff.mpr h.le⟩
    exact ⟨⟨u,(cap_on_boundary h).trans (Prod.ext x.symm rfl)⟩,by simp [cylinder,x,h,ha.le]⟩

end
end TrexagonTransfer.MarkedBandBall
