import TrexagonCompat
import StandardBraidView

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set
noncomputable section

noncomputable def triangleGauge (p : ScreenPlane) : ℝ := max (max (-p.1) (-p.2)) ((p.1+p.2)/14)
noncomputable def pentagonGauge (p : ScreenPlane) : ℝ :=
  max (max ((5*p.2-p.1)/12) (p.2/3)) (max ((5*p.1-2*p.2)/29) (min (-p.1) (-p.2)))

theorem gauges_pos {p : ScreenPlane} (pn : p ≠ 0) : 0 < triangleGauge p ∧ 0 < pentagonGauge p := by
  constructor
  · by_contra! h
    simp only [triangleGauge,max_le_iff] at h
    rcases h with ⟨⟨l,r⟩,k⟩
    apply pn; apply Prod.ext <;> change _ = (0:ℝ) <;> linarith
  · by_contra! h
    simp only [pentagonGauge,max_le_iff,min_le_iff] at h
    rcases h with ⟨⟨f,g⟩,j,k|k⟩ <;>
      apply pn <;> apply Prod.ext <;> change _ = (0:ℝ) <;> linarith

theorem gauges_continuous : Continuous triangleGauge ∧ Continuous pentagonGauge := by
  constructor
  · unfold triangleGauge; fun_prop
  · unfold pentagonGauge; fun_prop

theorem gauges_smul (p : ScreenPlane) {t : ℝ} (ht : 0 ≤ t) :
    triangleGauge (t • p) = t * triangleGauge p ∧
    pentagonGauge (t • p) = t * pentagonGauge p := by
  constructor <;>
    simp only [triangleGauge,pentagonGauge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      mul_max_of_nonneg _ _ ht,mul_min_of_nonneg _ _ ht] <;>
    congr 1 <;> first | ring | congr 1 <;> ring

noncomputable def screenBoundary (p : ScreenPlane) : Prop :=
  (5*p.2-p.1=12 ∧ -17≤p.1 ∧ p.1≤3) ∨
  (p.2=3 ∧ 3≤p.1 ∧ p.1≤7) ∨
  (5*p.1-2*p.2=29 ∧ -1≤p.1 ∧ p.1≤7) ∨
  (p.1= -1 ∧ -17≤p.2 ∧ p.2≤15) ∨
  (p.1+p.2=14 ∧ -1≤p.1 ∧ p.1≤15) ∨
  (p.2= -1 ∧ -17≤p.1 ∧ p.1≤15)

private theorem max_level (a b c : ℝ) : max a b = c ↔ a ≤ c ∧ b ≤ c ∧ (a = c ∨ b = c) := by
  rw [max_eq_iff]
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> simp [h]
  · rintro ⟨h,j,rfl|rfl⟩ <;> simp [*]

local syntax "linearFaces" : tactic
macro_rules
  | `(tactic|linearFaces) => `(tactic| first | assumption | linarith | (constructor <;> linearFaces) | (left; linearFaces) | (right; linearFaces))

private theorem triangle_level (p : ScreenPlane) :
    triangleGauge p = 1 ↔
      -p.1 ≤ 1 ∧ -p.2 ≤ 1 ∧ (p.1+p.2)/14 ≤ 1 ∧
      (-p.1=1 ∨ -p.2=1 ∨ (p.1+p.2)/14=1) := by
  simp only [triangleGauge,max_level,max_le_iff]
  tauto

private theorem pentagon_level (p : ScreenPlane) :
    pentagonGauge p = 1 ↔
      (5*p.2-p.1)/12 ≤ 1 ∧ p.2/3 ≤ 1 ∧ (5*p.1-2*p.2)/29 ≤ 1 ∧
      (-p.1 ≤ 1 ∨ -p.2 ≤ 1) ∧
      ((5*p.2-p.1)/12=1 ∨ p.2/3=1 ∨ (5*p.1-2*p.2)/29=1 ∨
        (-p.1=1 ∧ -p.1 ≤ -p.2) ∨ (-p.2=1 ∧ -p.2 ≤ -p.1)) := by
  unfold pentagonGauge
  generalize (5*p.2-p.1)/12 = A
  generalize p.2/3 = B
  generalize (5*p.1-2*p.2)/29 = C
  generalize -p.1 = D
  generalize -p.2 = E
  simp only [max_level,max_le_iff,min_le_iff,min_eq_iff]
  tauto

theorem boundary_iff_gauges (p : ScreenPlane) :
    screenBoundary p ↔ triangleGauge p = 1 ∨ pentagonGauge p = 1 := by
  rw [triangle_level,pentagon_level]
  constructor
  · rintro (⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩)
    · right; by_cases cut : -p.1 ≤ 1 <;> linearFaces
    · right; linearFaces
    · right; by_cases cut : -p.1 ≤ 1 <;> linearFaces
    · by_cases cut : -p.2 ≤ 1; · left; linearFaces
      right; linearFaces
    · left; linearFaces
    · by_cases cut : -p.1 ≤ 1; · left; linearFaces
      right; linearFaces
  · unfold screenBoundary
    rintro (⟨_,_,_,h|h|h⟩|⟨_,_,_,l|l,h|h|h|⟨h,j⟩|⟨h,j⟩⟩) <;> linearFaces

private noncomputable def pathPoint (i : Fin 6) (s : ℝ) : ScreenPlane :=
  ![((-17)+20*s,-1+4*s),(3+4*s,3),(7-8*s,3-20*s),
    (-1,-17+32*s),(-1+16*s,15-16*s),(15-32*s,-1)] i

private theorem pathPoint_eq (i : Fin 6) (s : ℝ) :
    pathPoint i s = centered (edge (standardVertices i) (standardVertices (i+1)) s) := by
  fin_cases i
  · change (-17+20*s,-1+4*s) = (16*((1-s)*(-1)+s*(1/4))-1,16*((1-s)*(0)+s*(1/4))-1)
    apply Prod.ext <;> dsimp <;> ring
  · change (3+4*s,3) = (16*((1-s)*(1/4)+s*(1/2))-1,16*((1-s)*(1/4)+s*(1/4))-1)
    apply Prod.ext <;> dsimp <;> ring
  · change (7-8*s,3-20*s) = (16*((1-s)*(1/2)+s*(0))-1,16*((1-s)*(1/4)+s*(-1))-1)
    apply Prod.ext <;> dsimp <;> ring
  · change (-1,-17+32*s) = (16*((1-s)*(0)+s*(0))-1,16*((1-s)*(-1)+s*(1))-1)
    apply Prod.ext <;> dsimp <;> ring
  · change (-1+16*s,15-16*s) = (16*((1-s)*(0)+s*(1))-1,16*((1-s)*(1)+s*(0))-1)
    apply Prod.ext <;> dsimp <;> ring
  · change (15-32*s,-1) = (16*((1-s)*(1)+s*(-1))-1,16*((1-s)*(0)+s*(0))-1)
    apply Prod.ext <;> dsimp <;> ring

private theorem pathPoint_boundary (i : Fin 6) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    screenBoundary (pathPoint i s) := by
  obtain ⟨l,r⟩ := hs
  fin_cases i
  · change screenBoundary (-17+20*s,-1+4*s)
    unfold screenBoundary
    left; dsimp; constructor <;> linearFaces
  · change screenBoundary (3+4*s,3)
    unfold screenBoundary
    right; left; dsimp; constructor <;> linearFaces
  · change screenBoundary (7-8*s,3-20*s)
    unfold screenBoundary
    right; right; left; dsimp; constructor <;> linearFaces
  · change screenBoundary (-1,-17+32*s)
    unfold screenBoundary
    right; right; right; left; dsimp; constructor <;> linearFaces
  · change screenBoundary (-1+16*s,15-16*s)
    unfold screenBoundary
    right; right; right; right; left; dsimp; constructor <;> linearFaces
  · change screenBoundary (15-32*s,-1)
    unfold screenBoundary
    right; right; right; right; right; dsimp; constructor <;> linearFaces

theorem centered_trace_iff (p : ScreenPlane) :
    (∃ v, centered (polygonMap standardVertices v) = p) ↔ screenBoundary p := by
  have closed_hit (i : Fin 6) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ∃ v, centered (polygonMap standardVertices v) = pathPoint i s := by
    rw [pathPoint_eq]
    by_cases strict : s<1
    · exact ⟨(i,⟨s,hs.1,strict⟩),rfl⟩
    · have e : s=1 := le_antisymm hs.2 (le_of_not_gt strict)
      refine ⟨(i+1,⟨0,by norm_num,by norm_num⟩),?_⟩
      simp [polygonMap,edge,e]
  constructor
  · rintro ⟨⟨i,s⟩,rfl⟩
    change screenBoundary (centered (edge _ _ _))
    rw [←pathPoint_eq]
    exact pathPoint_boundary i ⟨s.property.1,s.property.2.le⟩
  · rcases p with ⟨x,y⟩
    rintro (⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩)
    all_goals dsimp at *
    case mpr.inl =>
      obtain ⟨v,h⟩ := closed_hit 0 ((x+17)/20) ⟨by linarith,by linarith⟩
      exact ⟨v,h.trans (Prod.ext (by dsimp [pathPoint]; linarith) (by dsimp [pathPoint]; linarith))⟩
    all_goals first
      | (obtain ⟨v,h⟩ := closed_hit 1 ((x-3)/4) ⟨by linarith,by linarith⟩
         exact ⟨v,h.trans (Prod.ext (by dsimp [pathPoint]; linarith) (by dsimp [pathPoint]; linarith))⟩)
      | (obtain ⟨v,h⟩ := closed_hit 2 ((7-x)/8) ⟨by linarith,by linarith⟩
         exact ⟨v,h.trans (Prod.ext (by dsimp [pathPoint]; linarith) (by dsimp [pathPoint]; linarith))⟩)
      | (obtain ⟨v,h⟩ := closed_hit 3 ((y+17)/32) ⟨by linarith,by linarith⟩
         exact ⟨v,h.trans (Prod.ext (by dsimp [pathPoint]; linarith) (by dsimp [pathPoint]; linarith))⟩)
      | (obtain ⟨v,h⟩ := closed_hit 4 ((x+1)/16) ⟨by linarith,by linarith⟩
         exact ⟨v,h.trans (Prod.ext (by dsimp [pathPoint]; linarith) (by dsimp [pathPoint]; linarith))⟩)
      | (obtain ⟨v,h⟩ := closed_hit 5 ((15-x)/32) ⟨by linarith,by linarith⟩
         exact ⟨v,h.trans (Prod.ext (by dsimp [pathPoint]; linarith) (by dsimp [pathPoint]; linarith))⟩)

theorem centered_ray_radii {p : ScreenPlane} (pn : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    (∃ v, centered (polygonMap standardVertices v) = t • p) ↔
      t = (triangleGauge p)⁻¹ ∨ t = (pentagonGauge p)⁻¹ := by
  rw [centered_trace_iff,boundary_iff_gauges,(gauges_smul p ht.le).1,(gauges_smul p ht.le).2]
  obtain ⟨pt,pp⟩ := gauges_pos pn
  have lift (c : ℝ) (hp : 0<c) : t*c = 1 ↔ t=c⁻¹ := by
    rw [← one_div,eq_div_iff hp.ne']
  exact or_congr (lift _ pt) (lift _ pp)

theorem continuous_ordered_radii :
    let D := {p : ScreenPlane // p ≠ 0}
    Continuous (fun p : D => min (triangleGauge p.val)⁻¹ (pentagonGauge p.val)⁻¹) ∧
    Continuous (fun p : D => max (triangleGauge p.val)⁻¹ (pentagonGauge p.val)⁻¹) := by
  dsimp only
  have lo := (gauges_continuous.1.comp (continuous_subtype_val (p := fun p : ScreenPlane => p ≠ 0))).inv₀
    (fun p => (gauges_pos p.2).1.ne')
  have hi := (gauges_continuous.2.comp (continuous_subtype_val (p := fun p : ScreenPlane => p ≠ 0))).inv₀
    (fun p => (gauges_pos p.2).2.ne')
  exact ⟨lo.min hi,lo.max hi⟩

noncomputable def onTriangleVisit (i : Fin 6) (s : ℝ) : Prop :=
  (i=3 ∧ 1/2 ≤ s) ∨ i=4 ∨ (i=5 ∧ s≤1/2)

theorem visit_gauge (i : Fin 6) (s : Ico (0:ℝ) 1) :
    let p := centered (polygonMap standardVertices (i,s))
    (onTriangleVisit i s → triangleGauge p = 1) ∧
    (¬onTriangleVisit i s → pentagonGauge p = 1) := by
  change (onTriangleVisit i s → triangleGauge (centered (edge _ _ _))=1) ∧
    (¬onTriangleVisit i s → pentagonGauge (centered (edge _ _ _))=1)
  rw [←pathPoint_eq]
  obtain ⟨lo,hi⟩ := s.property
  fin_cases i
  · change (onTriangleVisit 0 s → triangleGauge (pathPoint 0 s) = 1) ∧ (¬onTriangleVisit 0 s → pentagonGauge (pathPoint 0 s) = 1)
    have e : pathPoint 0 s = (-17+20*s.val,-1+4*s.val) := rfl
    rw [e,triangle_level,pentagon_level]
    simp [show (0 : Fin 6) ≠ 3 by decide,show (0 : Fin 6) ≠ 4 by decide,show (0 : Fin 6) ≠ 5 by decide,onTriangleVisit] <;> first | linearFaces | (constructor <;> intro h <;> linearFaces)
  · change (onTriangleVisit 1 s → triangleGauge (pathPoint 1 s) = 1) ∧ (¬onTriangleVisit 1 s → pentagonGauge (pathPoint 1 s) = 1)
    have e : pathPoint 1 s = (3+4*s.val,3) := rfl
    rw [e,triangle_level,pentagon_level]
    simp [show (1 : Fin 6) ≠ 3 by decide,show (1 : Fin 6) ≠ 4 by decide,show (1 : Fin 6) ≠ 5 by decide,onTriangleVisit] <;> first | linearFaces | (constructor <;> intro h <;> linearFaces)
  · change (onTriangleVisit 2 s → triangleGauge (pathPoint 2 s) = 1) ∧ (¬onTriangleVisit 2 s → pentagonGauge (pathPoint 2 s) = 1)
    have e : pathPoint 2 s = (7-8*s.val,3-20*s.val) := rfl
    rw [e,triangle_level,pentagon_level]
    simp [show (2 : Fin 6) ≠ 3 by decide,show (2 : Fin 6) ≠ 4 by decide,show (2 : Fin 6) ≠ 5 by decide,onTriangleVisit] <;> first | linearFaces | (constructor <;> intro h <;> linearFaces)
  · change (onTriangleVisit 3 s → triangleGauge (pathPoint 3 s) = 1) ∧ (¬onTriangleVisit 3 s → pentagonGauge (pathPoint 3 s) = 1)
    have e : pathPoint 3 s = (-1,-17+32*s.val) := rfl
    rw [e,triangle_level,pentagon_level]
    simp [show (3 : Fin 6) ≠ 4 by decide,show (3 : Fin 6) ≠ 5 by decide,onTriangleVisit] <;> first | linearFaces | (constructor <;> intro h <;> linearFaces)
  · change (onTriangleVisit 4 s → triangleGauge (pathPoint 4 s) = 1) ∧ (¬onTriangleVisit 4 s → pentagonGauge (pathPoint 4 s) = 1)
    have e : pathPoint 4 s = (-1+16*s.val,15-16*s.val) := rfl
    rw [e,triangle_level,pentagon_level]
    simp [show (4 : Fin 6) ≠ 3 by decide,show (4 : Fin 6) ≠ 5 by decide,onTriangleVisit] <;> first | linearFaces | (constructor <;> intro h <;> linearFaces)
  · change (onTriangleVisit 5 s → triangleGauge (pathPoint 5 s) = 1) ∧ (¬onTriangleVisit 5 s → pentagonGauge (pathPoint 5 s) = 1)
    have e : pathPoint 5 s = (15-32*s.val,-1) := rfl
    rw [e,triangle_level,pentagon_level]
    simp [show (5 : Fin 6) ≠ 3 by decide,show (5 : Fin 6) ≠ 4 by decide,onTriangleVisit] <;> first | linearFaces | (constructor <;> intro h <;> linearFaces)

end
end Trefoil.OneHole.Extraction.SideDiagram
