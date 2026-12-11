import TrexagonCompat
import TrexagonPhysicalFanClearance
import PhysicalRemoteCornerClearance
import Mathlib.Tactic.Module

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Metric Tangle PhysicalWall

theorem aligned_corner_clearance (K : AnalyticKnot) {a j t p : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (before : j<t) (exp : Exposed K a)
    (order : Aligned (source K a t) (axis K a t)) (fan : Slide.SourceFan K a j)
    (hp : p∈Ioo (0:ℝ) 1) (hit : K.curve j-K.curve t=p • axis K a t) :
    ∃ δ>0, ∀ l r b : ℝ, dist l j<δ → dist r j<δ → dist b t<δ →
      l<r → ∀ {v w m n m' n' : ℝ}, v∈Ioo (0:ℝ) 1 → w∈Ioo (0:ℝ) 1 →
      edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w →
      m∈Ioo (0:ℝ) 1 → n∈Ioo (0:ℝ) 1 → m'∈Ioo (0:ℝ) 1 → n'∈Ioo (0:ℝ) 1 →
      let x := edge (K.curve l) (K.curve r) v
      let early := asymmetricCorner x (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1
      let late := asymmetricCorner x (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1
      Disjoint (AlignedCut.sweep (K.curve b) late) (shortcut K a l) ∧
        Disjoint (AlignedCut.sweep (K.curve b) (shortcut K r b)) early ∧
        Disjoint (AlignedCut.sweep (K.curve b) late) early := by
  let lo := fan.l
  let hi := min fan.r ((j+t)/2)
  have low : lo<j := fan.lb
  have high : j<hi := lt_min fan.br (by linarith)
  have endBound : hi ≤ t := (min_le_right ..).trans (by linarith)
  obtain ⟨d,dp,remote⟩ := physical_remote_corner_clearance K ha ht exp order low high
    fan.al.le endBound hp hit
  let δ := min d (min (j-lo) (hi-j))
  have pos : 0<δ := lt_min dp (lt_min (sub_pos.mpr low) (sub_pos.mpr high))
  refine ⟨δ,pos,?_⟩
  intro l r b nearL nearR nearB lr v w m n m' n' hv hw crossing hm hn hm' hn'
  have within : δ ≤ d := min_le_left ..
  obtain ⟨remoteE,remoteL⟩ := remote l r b (nearL.trans_le within)
    (nearR.trans_le within) (nearB.trans_le within) (Ioo_subset_Icc_self hv) hm hn hm' hn'
  have lower : lo ≤ l := by
    have z := (abs_lt.mp (show |l-j|<δ by simpa only [Real.dist_eq] using! nearL)).1
    have bound : δ ≤ j-lo := (min_le_right ..).trans (min_le_left ..)
    linarith
  have upper : r ≤ hi := by
    have z := (abs_lt.mp (show |r-j|<δ by simpa only [Real.dist_eq] using! nearR)).2
    have bound : δ ≤ hi-j := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨localE,localL,corners⟩ := physical_local_corner_clearance fan (lo:=lo) (hi:=hi)
    le_rfl (min_le_left ..) ⟨lower,lr,upper⟩ hv hw crossing hm hn hm' hn'
  refine ⟨Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_,corners⟩
  · intro y hy h
    rcases h with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · rcases le_total s lo with hl|hl
      · exact Set.disjoint_left.mp remoteE hy ⟨s,⟨hs.1,hl⟩,rfl⟩
      · exact Set.disjoint_left.mp localE hy (.inl ⟨s,⟨hl,hs.2⟩,rfl⟩)
    · apply Set.disjoint_left.mp localE hy
      refine .inr ⟨1-s,⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩,?_⟩
      unfold edge; module
  · rintro _ ⟨s,hs,y,hy,rfl⟩ he
    rcases hy with ⟨z,hz,rfl⟩|side
    · rcases le_total z hi with hh|hh
      · exact Set.disjoint_left.mp localL ⟨s,hs,_,.inl ⟨z,⟨hz.1,hh⟩,rfl⟩,rfl⟩ he
      · exact Set.disjoint_left.mp remoteL ⟨s,hs,_,⟨z,⟨hh,hz.2⟩,rfl⟩,rfl⟩ he
    · exact Set.disjoint_left.mp localL ⟨s,hs,y,.inr side,rfl⟩ he

end Trefoil.OneHole.Extraction.DirectAligned
