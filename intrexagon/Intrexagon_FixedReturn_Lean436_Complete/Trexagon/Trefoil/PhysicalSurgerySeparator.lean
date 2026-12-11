import TrexagonCompat
import Trefoil.CommonSurgery
import MarkedChordSplitNeighborhood

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

theorem surgery_gap_of_split {A B L : Set Space} (ca : IsCompact A) (cb : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty) (surgery : L = A ∪ B) (split : SphereSeparated A B) :
    ∃ (W : Space ≃ₜ Space) (r δ : ℝ), 0 < δ ∧ δ < r ∧
      (∀ x ∈ A, ‖W x‖ < r-δ) ∧ (∀ x ∈ B, r+δ < ‖W x‖) ∧
      ∀ x ∈ L, δ < |‖W x‖ - r| := by
  obtain ⟨W,r,rp,inside,outside⟩ := split
  obtain ⟨p,hp,largest⟩ := ca.exists_isMaxOn ha W.continuous.norm.continuousOn
  obtain ⟨q,hq,smallest⟩ := cb.exists_isMinOn hb W.continuous.norm.continuousOn
  have small : ‖W p‖ < r := mem_ball_zero_iff.mp (inside hp)
  have large : r < ‖W q‖ := lt_of_not_ge (fun h => outside hq (mem_closedBall_zero_iff.mpr h))
  let δ := min (r-‖W p‖) (‖W q‖-r) / 2
  have dp : 0 < δ := half_pos (lt_min (sub_pos.mpr small) (sub_pos.mpr large))
  have dl : δ < r-‖W p‖ := by dsimp [δ] at dp ⊢; linarith [min_le_left (r-‖W p‖) (‖W q‖-r)]
  have dh : δ < ‖W q‖-r := by dsimp [δ] at dp ⊢; linarith [min_le_right (r-‖W p‖) (‖W q‖-r)]
  have low (x) (hx : x∈A) : ‖W x‖ < r-δ := by have h := largest hx; change ‖W x‖ ≤ ‖W p‖ at h; linarith
  have high (x) (hx : x∈B) : r+δ < ‖W x‖ := by have h := smallest hx; change ‖W q‖ ≤ ‖W x‖ at h; linarith
  refine ⟨W,r,δ,dp,by linarith [norm_nonneg (W p)],low,high,?_⟩
  intro x hx
  rcases surgery ▸ hx with l | h
  · exact (lt_abs.mpr (.inr (by linarith [low x l])))
  · exact (lt_abs.mpr (.inl (by linarith [high x h])))

theorem MarkedCrossingChart.uniform_surgery_annulus {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E)
    (split : SphereSeparated (C.componentTrace E.b false) (C.componentTrace E.b true)) :
    ∃ (W : Space ≃ₜ Space) (r δ : ℝ), 0 < δ ∧ δ < r ∧
      ∀ᶠ s in 𝓝[≠] E.b,
        (∀ x ∈ bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s), δ < |‖W x‖ - r|) ∧
        ∀ k : ℝ, |k| < 1/4 →
          ∀ x ∈ bandSmoothing (C.box s ∘ chordBand k)
            (railClosure (C.box s) (cylinderExterior (C.box s) (E.D.family s)) k), δ < |‖W x‖ - r| := by
  have traces := C.smoothingCircles_trace.self_of_nhds.1
  have compact (e : Bool) : IsCompact (C.componentTrace E.b e) :=
    (traces e).2 ▸ isCompact_range (traces e).1.continuous
  have inhabited (e : Bool) : (C.componentTrace E.b e).Nonempty := (traces e).2 ▸ range_nonempty _
  obtain ⟨W,r,δ,dp,dr,low,high,_⟩ :=
    surgery_gap_of_split (compact false) (compact true) (inhabited false) (inhabited true) rfl split
  have left : MapsTo W (C.componentTrace E.b false) (ball 0 (r-δ)) := fun _ hx => mem_ball_zero_iff.mpr (low _ hx)
  have right : MapsTo W (C.componentTrace E.b true) (closedBall 0 (r+δ))ᶜ :=
    fun _ hx h => not_le_of_gt (high _ hx) (mem_closedBall_zero_iff.mp h)
  have lower := C.fixed_sphere_near_event W (r-δ) left
    (fun _ hx h => right hx (closedBall_subset_closedBall (by linarith) h))
  have upper := C.fixed_sphere_near_event W (r+δ)
    (fun _ hx => ball_subset_ball (by linarith) (left hx)) right
  refine ⟨W,r,δ,dp,dr,?_⟩
  filter_upwards [lower.filter_mono nhdsWithin_le_nhds,upper.filter_mono nhdsWithin_le_nhds,
    C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds,C.common_oriented_surgery,self_mem_nhdsWithin]
      with s lo hi tr common diff
  have offsets (x) (hx : x ∈ C.componentTrace s false ∪ C.componentTrace s true) : δ < |‖W x‖-r| := by
    rcases hx with first | second
    · exact lt_abs.mpr (.inr (by linarith [mem_ball_zero_iff.mp (lo.1 first)]))
    · have h : r+δ < ‖W x‖ := lt_of_not_ge (fun le => hi.2.1 second (mem_closedBall_zero_iff.mpr le))
      exact lt_abs.mpr (.inl (by linarith))
  constructor
  · rw [lo.2.2 diff]
    exact offsets
  · intro k small
    rw [(common k small).1,(tr.1 false).2,(tr.1 true).2]
    exact offsets

end
end Trefoil.Tangle
