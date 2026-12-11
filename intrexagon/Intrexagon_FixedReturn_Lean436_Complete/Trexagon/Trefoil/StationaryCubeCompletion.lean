import TrexagonCompat
import Trefoil.StationaryRoomProtection
import Trefoil.StationaryPhysicalSides

namespace Trefoil.OneHole.Extraction
open Set Filter PhysicalWall Chunk9 Chunk9.Integration
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem StationaryRoomProtection.physical_sweeps {n : ℕ} {P : StationaryResolutionCube K a t n}
    (G : StationaryRoomProtection P) (j : Fin n) :
    ∀ᶠ z : Marks in 𝓝 ((a,P.diagram.site j),(P.diagram.site j,t)), ∀ A : Set (Fin n),
      let left := ⋃ k∈A, ⋃ (_ : G.fraction k<G.fraction j), closure (P.diagram.room k)
      let right := ⋃ k∈A, ⋃ (_ : G.fraction j<G.fraction k), closure (P.diagram.room k)
      Disjoint (AlignedCut.sweep (K.curve z.2.2) left) (closedArc K z.1.1 z.1.2 ∪ right) ∧
      Disjoint (AlignedCut.sweep (K.curve z.2.2) (closedArc K z.2.1 z.2.2)) right := by
  filter_upwards [G.swept_rooms j] with z all
  intro A
  have identityImage (S : Set Space) : (Homeomorph.refl Space).symm '' S = S := image_id S
  have clear := all (Homeomorph.refl Space) A (fun k _ _ y _ => by simpa using! G.positive.le)
  simpa only [identityImage] using! clear

theorem StationaryResolutionCube.opposite_corners {n : ℕ} (P : StationaryResolutionCube K a t n)
    (selected : Selected K a t i) {η : ℝ} (ηpos : 0<η) :
    ∃ l∈Ioo (t-η) t, ∃ r∈Ioo t (t+η),
      IsUnknot (P.diagram.resolve P.amplitude (P.diagram.physicalBits l)) ∧
      ¬IsUnknot (P.diagram.resolve P.amplitude (P.diagram.physicalBits r)) ∧
      ∃ j, P.diagram.physicalBits l j ≠ P.diagram.physicalBits r j := by
  obtain ⟨E,loc⟩ := selected.loss 1 one_pos
  let ε := min η (min (t-E.L) (E.R-t))
  have ep : 0<ε := lt_min ηpos (lt_min (sub_pos.mpr loc.bracket.2.1) (sub_pos.mpr loc.bracket.2.2.1))
  obtain ⟨l,hl,r,hr,_,_,left,right⟩ := P.both_shortcuts selected ep
  have within : ε≤η := min_le_left ..
  have lb : ε≤t-E.L := (min_le_right ..).trans (min_le_left ..)
  have rb : ε≤E.R-t := (min_le_right ..).trans (min_le_right ..)
  have yes := left.symm.trans (loc.before l ⟨by linarith [hl.1],hl.2⟩).2
  have no : ¬IsUnknot (P.diagram.resolve P.amplitude (P.diagram.physicalBits r)) :=
    fun h => (loc.after r ⟨hr.1,by linarith [hr.2]⟩).2 (right.trans h)
  refine ⟨l,⟨by linarith [hl.1],hl.2⟩,r,⟨hr.1,by linarith [hr.2]⟩,yes,no,?_⟩
  by_contra! equal
  exact no (funext equal ▸ yes)

theorem StationaryResolutionCube.changing_physical_switch {n : ℕ} (P : StationaryResolutionCube K a t n)
    (selected : Selected K a t i) (w : Fin n → Bool) :
    ∃ (j : Fin n) (u v : Fin n → Bool), u j≠v j ∧ (∀ k, k≠j → u k=v k) ∧
      (∀ k, u k≠w k → k≠j → j.val<k.val) ∧
      ¬(IsUnknot (P.diagram.resolve P.amplitude u) ↔ IsUnknot (P.diagram.resolve P.amplitude v)) ∧
      ∀ h x q : ℝ, x∈Ioo a t → q∈Ioo (0:ℝ) 1 →
        (P.diagram.bent (Function.update (SourceBumps.corner P.amplitude u) j h) x =
          edge (K.curve a) (K.curve t) q ↔ h=0 ∧ x=P.diagram.site j ∧ q=(P.diagram.chart j).fraction t) := by
  classical
  by_contra noSwitch
  have charts := ProofBlocks.stationary_charts_of_cube_switches P selected w (by
    intro j u v diff same order
    by_contra changes
    exact noSwitch ⟨j,u,v,diff,same,order,changes,fun h x q hx hq => P.single_switch_meeting j u h x q hx hq⟩)
  obtain ⟨δ,pos,excluded⟩ := stationaryCharts_excludesLoss (i:=i) charts
  obtain ⟨E,loss⟩ := selected.loss δ pos
  exact excluded E loss

namespace ProofBlocks

theorem classified_stationary_physical_cube (selected : Selected K a t i)
    (facts : Facts .developableNonfocal K a t i) (free : ¬HasTrefoilHexagon K)
    (models : StationarySiteModels K a t) :
    ∃ n, ∃ P : StationaryResolutionCube K a t n, Nonempty (StationaryRoomProtection P) ∧
      ∃ δ>0, ∃ left right : Fin n → Bool,
        (∀ l∈Ioo (t-δ) t, ¬contact K a l ∧ P.diagram.physicalBits l=left ∧
          AmbientIsotopic (shortcut K a l) (P.diagram.resolve P.amplitude left)) ∧
        (∀ r∈Ioo t (t+δ), ¬contact K a r ∧ P.diagram.physicalBits r=right ∧
          AmbientIsotopic (shortcut K a r) (P.diagram.resolve P.amplitude right)) := by
  obtain ⟨D,_,fixed⟩ := stationary_data facts
  have aligned := (stationary_order_or_trefoil_of_models selected models).resolve_right free
  obtain ⟨n,P,protectedRooms⟩ := stationary_cube_with_room_protection D fixed selected aligned
  exact ⟨n,P,protectedRooms,P.uniform_corners selected⟩
end ProofBlocks

end
end Trefoil.OneHole.Extraction
