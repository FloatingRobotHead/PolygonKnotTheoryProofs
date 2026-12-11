import TrexagonCompat
import TrexagonWallSwitchData
import TrexagonTwoPhysicalSwitches

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric Nondevelopable DirectSectors
open TrexagonTransfer.MarkedBandBall TrexagonTransfer.MarkedBandBall.DirectPin
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {a t : ℝ}

theorem ruling_cube_join (D : SourceBumps K a t 2) (F : WallData K a t)
    (ord : D.site 0 < D.site 1) (inv : F.x (D.site 1) < F.x (D.site 0))
    (mixed : F.color (D.site 1) ≠ F.color (D.site 0))
    (sector : let L := orientedWallChart F (D.site 0)
      SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1)
        (curveCoordinate K L a 2) a (D.site 0) (D.site 1) t)
    {ρ R : ℝ} (rp : 0<ρ) (inside : ρ<R)
    (box : ∀ z : Fin 2 → ℝ, (∀ k, |z k| < R) →
      D.family.regularEdges (t,z) ∧ ((∀ k, z k ≠ 0) → D.family.onlyJoins (t,z))) :
    let k := wallOrientation F (D.site 0)
    let ν (j : Fin 2) := F.coord 2 (D.chart j).normal-F.x (D.site j)*F.coord 1 (D.chart j).normal
    ∀ u v : ℝ, |u|=ρ → |v|=ρ → u*(k*ν 0)<0 → v*(k*ν 1)<0 →
      AmbientIsotopic (D.family.trace (t,![-u,-v])) (D.family.trace (t,![u,v])) := by
  let C := D.site 0
  let B := D.site 1
  let b := F.x B
  let c := F.x C
  let k := wallOrientation F C
  have phys (j : Fin 2) : D.site j ∈ physicalSites K a t := D.covers ▸ mem_range_self j
  have Csite := phys 0
  have Bsite := phys 1
  have at' := Csite.1.1.trans Csite.1.2
  obtain ⟨kn,_,_,⟨dC,dB⟩,ec,lc,eb,lb⟩ := wall_sector_switch_data F Csite Bsite ord inv mixed sector
  let threshold : Fin 2 → ℝ := ![b,c]
  let frame (j : Fin 2) := rulingFrame F.toRulingFrame (threshold j) (F.x (D.site j)) k kn
  let H (j : Fin 2) := rulingHeight F.toRulingFrame (threshold j) k
  let X (_ : Fin 2) := F.coord 0
  let h₀ (j : Fin 2) := -(H j (K.curve a))
  let x₀ (j : Fin 2) := -F.coord 0 (K.curve a)-F.x (D.site j)
  have hCoord j p : (frame j p).1 = H j p + h₀ j := by
    simpa only [H,h₀,sub_eq_add_neg] using! rulingFrame_height F.toRulingFrame (threshold j) (F.x (D.site j)) k kn p
  have xCoord j p : (frame j p).2.1 = X j p + x₀ j :=
    rulingFrame_axis F.toRulingFrame (threshold j) (F.x (D.site j)) k kn p
  have frac (j : Fin 2) : (D.chart j).fraction t = F.x (D.site j) := by
    have center := (D.chart j).contacts.self_of_nhds.2.2.1
    rw [(D.chart j).source_at,(D.chart j).height_at,zero_smul,add_zero] at center
    have chordEq := center.symm.trans (F.hit (D.site j) (phys j))
    have h := congrArg (fun p => (frame j p).2.1) chordEq
    dsimp only [frame] at h
    rw [rulingFrame_edge,rulingFrame_edge] at h
    change (D.chart j).fraction t - F.x (D.site j) = F.x (D.site j)-F.x (D.site j) at h
    linarith
  have chord j s : frame j (edge (K.curve a) (K.curve t) s) = (0,(s-(D.chart j).fraction t,0)) := by
    rw [frac]
    exact rulingFrame_edge F.toRulingFrame (threshold j) (F.x (D.site j)) k kn s
  have velocity (j : Fin 2) : 0 < H j (deriv K.curve (D.site j)) := by
    fin_cases j
    · exact dC
    · exact dB
  have shift (j : Fin 2) (s : ℝ) : H j (K.curve s) + h₀ j = H j (K.curve s-K.curve a) := by
    rw [map_sub]
    rfl
  have lower j s (hs : s ∈ Icc a (D.site j)) : H j (K.curve s)+h₀ j ≤ 0 := by
    rw [shift]
    fin_cases j
    · exact ec s hs
    · exact eb s hs
  have upper j s (hs : s ∈ Icc (D.site j) t) : 0 ≤ H j (K.curve s)+h₀ j := by
    rw [shift]
    fin_cases j
    · exact lc s hs
    · exact lb s hs
  dsimp only
  intro u v hu hv lu lv
  exact (D.both_pinned_coefficient_switches at' ord rp inside hu hv box
    frame H X h₀ x₀ hCoord xCoord chord velocity lower upper lu.le lv.le).2.2

end
end Trefoil.OneHole.Extraction.SourceBumps
