import TrexagonCompat
import TrexagonPinnedSlab
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Filter Metric Topology
noncomputable section

structure EdgeSpeeds (F : SplitEdge) where
  dh : ℝ → ℝ
  dx : ℝ → ℝ
  heightCont : ContinuousAt dh F.active
  axisCont : ContinuousAt dx F.active
  tangent : ∀ᶠ s in 𝓝 F.active,
    HasDerivAt (fun u => (F.point u).1) (dh s) s ∧
    HasDerivAt (fun u => (F.point u).2.1) (dx s) s

noncomputable def tiltedHeight (F : SplitEdge) (η s : ℝ) := (F.point s).1 + η*(F.point s).2.1

theorem EdgeSpeeds.increasing_at_tilt {F : SplitEdge} (D : EdgeSpeeds F) (η : ℝ)
    (pos : 0 < D.dh F.active + η * D.dx F.active) :
    ∃ W : Set ℝ, IsOpen W ∧ F.active ∈ W ∧
      StrictMonoOn (tiltedHeight F η) W ∧
      ∃ m > (0:ℝ), ∀ s ∈ W, m < deriv (tiltedHeight F η) s := by
  let d (s) := D.dh s + η*D.dx s
  let m := d F.active / 2
  have mp : 0 < m := half_pos pos
  have cm : ContinuousAt d F.active := D.heightCont.add (continuousAt_const.mul D.axisCont)
  have gap : ∀ᶠ s in 𝓝 F.active, m < d s := continuousAt_const.eventually_lt cm (half_lt_self pos)
  obtain ⟨r,rp,all⟩ := Metric.eventually_nhds_iff.mp (D.tangent.and gap)
  let W := Ioo (F.active-r) (F.active+r)
  have wa : F.active ∈ W := ⟨by linarith,by linarith⟩
  have data (s : ℝ) (hs : s ∈ W) : HasDerivAt (tiltedHeight F η) (d s) s ∧ m < d s := by
    have sd : dist s F.active < r := by
      rw [Real.dist_eq,abs_lt]
      have hl := hs.1
      have hr := hs.2
      constructor <;> linarith
    obtain ⟨⟨dh,dx⟩,pos⟩ := all sd
    exact ⟨dh.add (dx.const_mul η),pos⟩
  refine ⟨W,isOpen_Ioo,wa,?_,m,mp,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · exact fun s hs => (data s hs).1.continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨hd,bd⟩ := data s (interior_subset hs)
      rw [hd.deriv]
      exact mp.trans bd
  · intro s hs
    obtain ⟨hd,bd⟩ := data s hs
    rwa [hd.deriv]

theorem common_positive_tilt {F G : SplitEdge} (D : EdgeSpeeds F) (E : EdgeSpeeds G)
    (sourceSpeed : 0 < D.dh F.active)
    (chordHeight : E.dh G.active = 0) (chordAxis : 0 < E.dx G.active) :
    ∃ η > (0:ℝ), η ≤ 1 ∧
      (∃ W : Set ℝ, IsOpen W ∧ F.active ∈ W ∧ StrictMonoOn (tiltedHeight F η) W ∧
        ∃ m > (0:ℝ), ∀ s ∈ W, m < deriv (tiltedHeight F η) s) ∧
      (∃ W : Set ℝ, IsOpen W ∧ G.active ∈ W ∧ StrictMonoOn (tiltedHeight G η) W ∧
        ∃ m > (0:ℝ), ∀ s ∈ W, m < deriv (tiltedHeight G η) s) := by
  let speed (e : ℝ) := D.dh F.active + e*D.dx F.active
  have cont : Continuous speed := continuous_const.add (continuous_id.mul continuous_const)
  have near : ∀ᶠ e in 𝓝 (0:ℝ), 0 < speed e :=
    continuousAt_const.eventually_lt cont.continuousAt (by simpa [speed] using! sourceSpeed)
  obtain ⟨d,dp,ok⟩ := Metric.eventually_nhds_iff.mp near
  let η := min d 1 / 2
  have mpos := lt_min dp (zero_lt_one' ℝ)
  have ep : 0 < η := half_pos mpos
  have ed : η < d := (half_lt_self mpos).trans_le (min_le_left ..)
  have el : η ≤ 1 := (half_lt_self mpos).le.trans (min_le_right ..)
  have hs := ok (show dist η 0 < d by simpa [Real.dist_eq,abs_of_pos ep] using! ed)
  have hg : 0 < E.dh G.active + η*E.dx G.active := by
    rw [chordHeight,zero_add]
    exact mul_pos ep chordAxis
  exact ⟨η,ep,el,D.increasing_at_tilt η hs,E.increasing_at_tilt η hg⟩

theorem common_slab_from_tangents (F G : SplitEdge)
    (D : EdgeSpeeds F) (E : EdgeSpeeds G) (sourceSpeed : 0 < D.dh F.active)
    (chordHeight : E.dh G.active = 0) (chordAxis : 0 < E.dx G.active)
    (start : F.point F.start = G.point G.start) (finish : F.point F.finish = G.point G.finish)
    (meet : ∀ s ∈ Ioo F.start F.finish, ∀ t ∈ Ioo G.start G.finish,
      F.point s = G.point t → s = F.active ∧ t = G.active)
    (far : (F.point F.start).2 ≠ 0)
    (low : ∀ p ∈ F.early ∪ G.early, p.1 ≤ 0)
    (high : ∀ p ∈ F.late ∪ G.late, 0 ≤ p.1) :
    ∃ η > (0:ℝ), η ≤ 1 ∧ ∃ r > (0:ℝ), ∃ V : XYZ ≃ₜ XYZ, ∃ α > (0:ℝ),
      (∀ p, (V p).2 = p.2) ∧ (∀ p, ‖p.2‖ ≤ r → (V p).1 = p.1+η*p.2.1) ∧
      Nonempty (EdgeWindow F V r α) ∧ Nonempty (EdgeWindow G V r α) := by
  obtain ⟨η,ep,el,⟨W,wo,wa,mf,_⟩,⟨U,uo,ua,mg,_⟩⟩ :=
    common_positive_tilt D E sourceSpeed chordHeight chordAxis
  exact ⟨η,ep,el,common_edge_slab F G start finish meet far low high η
    ⟨W,wo,wa,mf⟩ ⟨U,uo,ua,mg⟩⟩

end
end TrexagonTransfer.MarkedBandBall.DirectPin
