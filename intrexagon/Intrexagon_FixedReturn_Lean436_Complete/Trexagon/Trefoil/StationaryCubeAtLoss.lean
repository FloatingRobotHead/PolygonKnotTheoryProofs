import TrexagonCompat
import Trefoil.StationaryPhysicalResolutions
import Trefoil.StationarySplitReduction

namespace Trefoil.OneHole.Extraction
open Set Filter Metric GraphMetric Topology Chunk9 Chunk9.Integration
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem SourceBumps.central_meetings {n : ℕ} (D : SourceBumps K a t n)
    (b : Fin n → ℝ) {u w : ℝ} (hu : u∈Ioo a t) (hw : w∈Ioo (0:ℝ) 1) :
    D.bent b u = edge (K.curve a) (K.curve t) w ↔
      ∃ j, b j=0 ∧ u=D.site j ∧ w=(D.chart j).fraction t := by
  have base (j) := (D.chart j).contacts.self_of_nhds
  have center (j) := (D.bump j).one_of_mem_closedBall (mem_closedBall_self (D.bump j).rIn_pos.le)
  constructor
  · intro eq
    by_cases here : ∃ j, u∈ball (D.site j) (D.bump j).rOut
    · obtain ⟨j,hj⟩ := here
      rw [D.bent_on b hj] at eq
      obtain ⟨us,hb,frac⟩ := (base j).2.2.2 _ (D.localizes j hj).1 _ _ eq
      rw [(D.chart j).source_at] at us
      rw [us,center,mul_one,(D.chart j).height_at] at hb
      exact ⟨j,hb,us,frac⟩
    · push_neg at here
      rw [D.bent_off b here] at eq
      have site : u∈physicalSites K a t := ⟨hu,w,hw,eq⟩
      obtain ⟨j,rfl⟩ := D.covers.symm ▸ site
      exact (here j (mem_ball_self (D.bump j).rOut_pos)).elim
  · rintro ⟨j,zero,rfl,rfl⟩
    rw [D.bent_on b (mem_ball_self (D.bump j).rOut_pos),zero,zero_mul,zero_smul,add_zero]
    simpa only [(D.chart j).source_at,(D.chart j).height_at,zero_smul,add_zero] using! (base j).2.2.1

structure StationaryResolutionCube (K : AnalyticKnot) (a t : ℝ) (n : ℕ) where
  diagram : SourceBumps K a t n
  ordered : StrictMono diagram.site
  amplitude : ℝ
  positive : 0<amplitude
  embedded : ∀ bits, ∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧ range f=diagram.resolve amplitude bits
  supported : ∀ bits j u, u∈ball (diagram.site j) (diagram.bump j).rOut →
    diagram.bent (SourceBumps.corner amplitude bits) u∈diagram.room j
  discriminant : ∀ b : Fin n → ℝ, (∀ j, |b j|≤amplitude) → (diagram.clear t b ↔ ∀ j, b j≠0)
  compare : ∀ᶠ s in 𝓝 t, s≠t → AmbientIsotopic (shortcut K a s) (diagram.resolve amplitude (diagram.physicalBits s))

theorem stationary_resolution_cube_in_rooms (R : ContactRuling K a t)
    (fixed : FixedFocalHits R.tracking) (selected : Selected K a t i)
    (O : ℝ → Set Space) (openAt : ∀ j∈physicalSites K a t, O j∈𝓝 (K.curve j)) :
    ∃ n, ∃ P : StationaryResolutionCube K a t n, ∀ j, P.diagram.room j⊆O (P.diagram.site j) := by
  have turn := selected.loss.in_source_turn
  obtain ⟨n,D,order,inRooms⟩ := R.stationary_source_bumps fixed turn.2 O openAt
  obtain ⟨E,loc⟩ := selected.loss 1 one_pos
  have regular : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s := by
    filter_upwards [Ioo_mem_nhds loc.bracket.2.1 loc.bracket.2.2.1] with s hs ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (loc.before s ⟨hs.1.le,lt⟩).1
    · exact (loc.after s ⟨gt,hs.2.le⟩).1
  have endInd := R.stationary_line_transverse fixed (u:=t) (z:=1) ⟨turn.1.le,turn.2.le⟩
    (by simp [edge])
  have anchorInd := R.stationary_line_transverse fixed (u:=a) (z:=0) ⟨le_rfl,by linarith⟩
    (by simp [edge])
  obtain ⟨ρ,pos,embed,support,disc,compare⟩ := D.physical_resolution turn anchorInd endInd regular
  exact ⟨n,⟨D,order,ρ,pos,embed,support,disc,compare⟩,inRooms⟩

theorem StationaryResolutionCube.both_shortcuts {n : ℕ} (P : StationaryResolutionCube K a t n)
    (selected : Selected K a t i) {η : ℝ} (hp : 0<η) :
    ∃ l∈Ioo (t-η) t, ∃ r∈Ioo t (t+η),
      ¬contact K a l ∧ ¬contact K a r ∧
      AmbientIsotopic (shortcut K a l) (P.diagram.resolve P.amplitude (P.diagram.physicalBits l)) ∧
      AmbientIsotopic (shortcut K a r) (P.diagram.resolve P.amplitude (P.diagram.physicalBits r)) := by
  obtain ⟨E,loc⟩ := selected.loss 1 one_pos
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp P.compare
  let h := min (min d η) (min (t-E.L) (E.R-t))/2
  have small := lt_min (lt_min dp hp) (lt_min (sub_pos.mpr loc.bracket.2.1) (sub_pos.mpr loc.bracket.2.2.1))
  have pos : 0<h := half_pos small
  have less := lt_min_iff.mp (half_lt_self small)
  have ds : h<d := less.1.trans_le (min_le_left ..)
  have es : h<η := less.1.trans_le (min_le_right ..)
  have lb : h<t-E.L := less.2.trans_le (min_le_left ..)
  have rb : h<E.R-t := less.2.trans_le (min_le_right ..)
  have left := inside (show t-h∈ball t d by rw [Real.ball_eq_Ioo]; constructor <;> linarith) (by linarith : t-h≠t)
  have right := inside (show t+h∈ball t d by rw [Real.ball_eq_Ioo]; constructor <;> linarith) (by linarith : t+h≠t)
  refine ⟨t-h,⟨by linarith,by linarith⟩,t+h,⟨by linarith,by linarith⟩,?_,?_,left,right⟩
  · exact (loc.before _ ⟨by linarith,by linarith⟩).1
  · exact (loc.after _ ⟨by linarith,by linarith⟩).1

namespace ProofBlocks

theorem stationary_charts_of_cube_switches {n : ℕ} (P : StationaryResolutionCube K a t n)
    (selected : Selected K a t i) (w : Fin n → Bool)
    (switches : ∀ (j : Fin n) (u v : Fin n → Bool), u j≠v j → (∀ k, k≠j → u k=v k) →
      (∀ k, u k≠w k → k≠j → j.val<k.val) →
      (IsUnknot (P.diagram.resolve P.amplitude u) ↔ IsUnknot (P.diagram.resolve P.amplitude v))) :
    StationaryCharts K a t := by
  apply stationaryCharts_of_packets
  intro η hp
  obtain ⟨l,hl,r,hr,_,_,left,right⟩ := P.both_shortcuts selected hp
  exact ⟨⟨l,r,hl,hr,n,P.diagram.resolve P.amplitude,_,_,w,left,right,switches⟩⟩
end ProofBlocks

end
end Trefoil.OneHole.Extraction
