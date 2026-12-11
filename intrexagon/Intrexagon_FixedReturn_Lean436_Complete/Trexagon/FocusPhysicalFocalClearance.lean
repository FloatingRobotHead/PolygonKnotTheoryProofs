import TrexagonCompat
import MovingFocusSourcePieces
import Trefoil.SmoothingIsotopy

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

theorem focal_source_height_window (K : AnalyticKnot) (focus : ℝ)
    (torsion : torsionNumerator K focus≠0) :
    ∃ (H : Space →L[ℝ] ℝ) (e r : ℝ), (e=1 ∨ e= -1) ∧ 0<r ∧
      H=e • binormalForm (deriv K.curve focus) (deriv (deriv K.curve) focus) ∧
      StrictMonoOn (fun s => H (K.curve s)) (Icc (focus-r) (focus+r)) := by
  let N := binormalForm (deriv K.curve focus) (deriv (deriv K.curve) focus)
  obtain ⟨e,b,r,unit,_,rp,_,_,mono⟩ := cubic_oriented_jet_and_monotonicity
    (focalHeight_analytic K focus N 0) (focalHeight_binormal_order K focus torsion)
  refine ⟨e • N,e,r,unit,rp,rfl,?_⟩
  intro s hs t ht st
  have boundS : s-focus∈Icc (-r) r := by constructor <;> linarith [hs.1,hs.2]
  have boundT : t-focus∈Icc (-r) r := by constructor <;> linarith [ht.1,ht.2]
  have h := mono 0 le_rfl boundS boundT (sub_lt_sub_right st focus)
  simp only [focalHeight,add_sub_cancel,map_sub,zero_mul,add_zero] at h
  change e*N (K.curve s)<e*N (K.curve t)
  linarith

theorem corner_strip_between_heights (H : Space →L[ℝ] ℝ) {X A P : Space}
    {lo hi g f : ℝ} (atX : H X∈Ioo lo hi)
    (atA : H A∈Icc lo hi) (atP : H P∈Icc lo hi) (terminal : f<1) :
    ∀ x∈Tangle.movingStrip X A P g f, H x∈Ioo lo hi := by
  rintro _ ⟨⟨h,y⟩,⟨⟨hh,_⟩,hy⟩,rfl⟩
  have image : H (Tangle.cornerArc X A P h y)=
      (1-h)*H X+((h-y)/2)*H A+((h+y)/2)*H P := by
    simp [Tangle.cornerArc,max_eq_right hy]
    ring
  have first : 0≤(h-y)/2 := by linarith [le_abs_self y]
  have second : 0≤(h+y)/2 := by linarith [neg_le_abs y]
  have middle : 0<1-h := by linarith [hh.2]
  rw [image]
  constructor
  · nlinarith [mul_pos middle (sub_pos.mpr atX.1),
      mul_nonneg first (sub_nonneg.mpr atA.1),mul_nonneg second (sub_nonneg.mpr atP.1)]
  · nlinarith [mul_pos middle (sub_pos.mpr atX.2),
      mul_nonneg first (sub_nonneg.mpr atA.2),mul_nonneg second (sub_nonneg.mpr atP.2)]

theorem focal_strips_avoid_local_source (K : AnalyticKnot)
    (H : Space →L[ℝ] ℝ) {left right l r : ℝ}
    (mono : StrictMonoOn (fun s => H (K.curve s)) (Icc left right))
    (hl : l∈Icc left right) (hr : r∈Icc left right) (lr : l<r)
    (A B : Space) {v : ℝ} (hv : v∈Ioo (0:ℝ) 1)
    (atA : H A∈Icc (H (K.curve l)) (H (K.curve r)))
    (atB : H B∈Icc (H (K.curve l)) (H (K.curve r))) :
    ∀ g f : ℝ, f<1 →
      let X := edge (K.curve l) (K.curve r) v
      Disjoint (Tangle.movingStrip X A (K.curve l) g f ∪
        Tangle.movingStrip X B (K.curve r) g f)
        (K.curve '' (Icc left right \ Ioo l r)) := by
  have sorted := mono hl hr lr
  have interior : H (edge (K.curve l) (K.curve r) v)∈
      Ioo (H (K.curve l)) (H (K.curve r)) := by
    simp only [edge,map_add,map_smul,smul_eq_mul]
    constructor
    · nlinarith [mul_pos hv.1 (sub_pos.mpr sorted)]
    · nlinarith [mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr sorted)]
  intro g f terminal
  dsimp only
  apply Set.disjoint_left.mpr
  rintro _ part ⟨s,⟨localS,retained⟩,rfl⟩
  have between : H (K.curve s)∈Ioo (H (K.curve l)) (H (K.curve r)) := by
    rcases part with early|late
    · exact corner_strip_between_heights H interior atA ⟨le_rfl,sorted.le⟩ terminal _ early
    · exact corner_strip_between_heights H interior atB ⟨sorted.le,le_rfl⟩ terminal _ late
  rcases le_or_gt s l with before|after
  · exact (not_le_of_gt between.1) (mono.monotoneOn localS hl before)
  · have beyond : r≤s := le_of_not_gt (fun lt => retained ⟨after,lt⟩)
    exact (not_le_of_gt between.2) (mono.monotoneOn hr localS beyond)

theorem cubic_focus_strip_clearance (K : AnalyticKnot) (focus : ℝ)
    (torsion : torsionNumerator K focus≠0) :
    ∃ (H : Space →L[ℝ] ℝ) (r : ℝ), 0<r ∧
      ∀ l∈Icc (focus-r) (focus+r), ∀ q∈Icc (focus-r) (focus+r), l<q →
      ∀ A B : Space, ∀ v∈Ioo (0:ℝ) 1,
        H A∈Icc (H (K.curve l)) (H (K.curve q)) →
        H B∈Icc (H (K.curve l)) (H (K.curve q)) →
        ∀ g f : ℝ, f<1 →
          let X := edge (K.curve l) (K.curve q) v
          Disjoint (Tangle.movingStrip X A (K.curve l) g f ∪
            Tangle.movingStrip X B (K.curve q) g f)
            (K.curve '' (Icc (focus-r) (focus+r) \ Ioo l q)) := by
  obtain ⟨H,e,r,_,rp,_,mono⟩ := focal_source_height_window K focus torsion
  exact ⟨H,r,rp,fun l hl q hq lq A B v hv ha hb =>
    focal_strips_avoid_local_source K H mono hl hq lq A B hv ha hb⟩

end Trefoil.MovingFocus
