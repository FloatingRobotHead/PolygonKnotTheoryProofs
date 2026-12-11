import TrexagonCompat
import TrexagonFanClearance
import Trefoil.SourceFan
import AsymmetricCorner
import AlignedSpectatorClearance

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Tangle Trexagon.FanClearance

theorem physical_local_corner_clearance {K : AnalyticKnot} {a j l r b lo hi v w : ℝ}
    (fan : Slide.SourceFan K a j)
    (left : fan.l ≤ lo) (right : hi ≤ fan.r)
    (window : lo ≤ l ∧ l < r ∧ r ≤ hi)
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (crossing : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    {m n m' n' : ℝ} (hm : m∈Ioo (0:ℝ) 1) (hn : n∈Ioo (0:ℝ) 1)
    (hm' : m'∈Ioo (0:ℝ) 1) (hn' : n'∈Ioo (0:ℝ) 1) :
    let x := edge (K.curve l) (K.curve r) v
    let early := asymmetricCorner x (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1
    let late := asymmetricCorner x (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1
    Disjoint (AlignedCut.sweep (K.curve b) late)
        (K.curve '' Icc lo l ∪ edge (K.curve a) (K.curve l) '' Icc 0 1) ∧
      Disjoint (AlignedCut.sweep (K.curve b)
        (K.curve '' Icc r hi ∪ edge (K.curve b) (K.curve r) '' Icc 0 1)) early ∧
      Disjoint (AlignedCut.sweep (K.curve b) late) early := by
  have depth (s : ℝ) (hs : s∈Icc lo hi) : 0 < fan.D (K.curve s) - fan.D (K.curve a) := by
    simpa only [fan.origin,map_sub] using!
      fan.positiveDepth s ⟨fan.al.trans_le (left.trans hs.1),(hs.2.trans right).trans_lt fan.ra⟩
  have ord : StrictMonoOn (fun s => (fan.N (K.curve s)-fan.N (K.curve a)) /
      (fan.D (K.curve s)-fan.D (K.curve a))) (Icc lo hi) := by
    intro s hs z hz sz
    simpa only [Slide.Fan.angle,fan.origin,map_sub] using!
      fan.ordered ⟨left.trans hs.1,hs.2.trans right⟩ ⟨left.trans hz.1,hz.2.trans right⟩ sz
  obtain ⟨f,g,af,ag,fa,fb,fx,low,high,gx,ga,gp,gb,gq⟩ :=
    tests_of_ordered_fan fan.N.toLinearMap fan.D.toLinearMap K.curve window depth ord hv hw crossing
  have result := local_clearances af ag fa fb fx (low l (right_mem_Icc.mpr window.1))
    (high r (left_mem_Icc.mpr window.2.2)) gx ga gp gb gq hm.1 hn.1 hm'.1 hn'.1
    (early:=K.curve '' Icc lo l) (late:=K.curve '' Icc r hi)
    (by rintro _ ⟨s,hs,rfl⟩; exact low s hs)
    (by rintro _ ⟨s,hs,rfl⟩; exact high s hs)
  dsimp only
  rw [asymmetricCorner_trace hm hn,asymmetricCorner_trace hm' hn']
  exact result

end Trefoil.OneHole.Extraction.DirectAligned
