import TrexagonCompat
import NondevelopableWallMetric
import Trefoil.StationaryCubeCompletion

namespace Trefoil.OneHole.Extraction
open Set Metric Filter GraphMetric Topology Nondevelopable Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

theorem sourceBumps_of_transverse_list {n : ℕ} (f : Fin n → ℝ)
    (cover : range f = physicalSites K a t) (inj : Function.Injective f) (turn : t<a+1)
    (transverse : ∀ j, LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve (f j)])
    (O : ℝ → Set Space) (allowed : ∀ i∈physicalSites K a t, O i∈𝓝 (K.curve i)) :
    ∃ D : SourceBumps K a t n, D.site=f ∧ ∀ j, D.room j⊆O (f j) := by
  classical
  have site (j : Fin n) : f j∈physicalSites K a t := cover ▸ mem_range_self j
  let chart (j : Fin n) := (chordHeightSite_of_transverse (site j) (transverse j)).some
  let center (j : Fin n) := K.curve (f j)
  have distinct : Function.Injective center := by
    intro j k eq
    rcases lt_trichotomy (f j) (f k) with lt|same|gt
    · exact False.elim (curve_distinct_short K lt (by linarith [(site j).1.1,(site k).1.2]) eq.symm)
    · exact inj same
    · exact False.elim (curve_distinct_short K gt (by linarith [(site j).1.2,(site k).1.1]) eq)
  obtain ⟨U,opened,apart⟩ := (finite_range center).t2_separation
  have safe (j) : U (center j) ∩ O (f j) ∈𝓝 (center j) :=
    inter_mem ((opened _).2.mem_nhds (opened _).1) (allowed _ (site j))
  choose r pos contained using fun j => Metric.mem_nhds_iff.mp (safe j)
  let room (j : Fin n) := ball (center j) (r j)
  let d (j : Fin n) := r j/2
  have dp (j) : 0<d j := half_pos (pos j)
  have window (j : Fin n) : (chart j).neighborhood ∩ Ioo a t ∩ K.curve ⁻¹' ball (center j) (d j) ∈𝓝 (f j) :=
    inter_mem (inter_mem (chart j).near_site (isOpen_Ioo.mem_nhds (site j).1))
      ((K.analytic _ trivial).continuousAt.eventually (ball_mem_nhds _ (dp j)))
  choose e ep near using fun j => Metric.mem_nhds_iff.mp (window j)
  let outside (j : Fin n) := min (e j) ((t-f j)/2)
  have op (j) : 0<outside j := lt_min (ep j) (half_pos (sub_pos.mpr (site j).1.2))
  let bump (j : Fin n) : ContDiffBump (f j) := ⟨outside j/2,outside j,half_pos (op j),half_lt_self (op j)⟩
  have cutWindow (j : Fin n) {u : ℝ} (h : u∈ball (f j) (bump j).rOut) :
      u∈(chart j).neighborhood ∩ Ioo a t ∧ K.curve u∈ball (center j) (d j) :=
    near j (ball_subset_ball (min_le_left ..) h)
  refine ⟨⟨f,cover,inj,chart,bump,fun j _ h => (cutWindow j h).1,?_,room,fun _ => isOpen_ball,
    ?_,d,dp,?_,fun j _ h => (cutWindow j h).2⟩,rfl,fun j _ h => (contained j h).2⟩
  · intro j
    change f j+outside j<t
    have h := min_le_right (e j) ((t-f j)/2)
    dsimp [outside]; linarith [(site j).1.2]
  · intro j k ne
    exact (apart (mem_range_self j) (mem_range_self k) (distinct.ne ne)).mono
      (fun _ h => (contained j h).1) (fun _ h => (contained k h).1)
  · intro j; exact ball_subset_ball (by dsimp [d]; linarith)

private theorem wall_independent_pair (F : WallData K a t) {s p l : ℝ} (nz : l ≠ 0)
    (tan : TangentAt K (K.curve t-K.curve a) F.U F.W s p l) :
    LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve s] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c relation j
  have eq : c 0 • (K.curve t-K.curve a) + c 1 • deriv K.curve s = 0 := by
    simpa [Fin.sum_univ_two] using! relation
  have two := F.tangent_axis_independent nz tan (c 1) (-(c 0)) (by
    simpa [neg_smul,sub_neg_eq_add,add_comm] using! eq)
  fin_cases j
  · simpa using! two.2
  · exact two.1

theorem selected_two_site_physical_cube {i early late : ℝ}
    (F : WallData K a t) (selected : Selected K a t i) (order : early < late)
    (cover : range (![early, late] : Fin 2 → ℝ) = physicalSites K a t)
    (O : ℝ → Set Space) (allowed : ∀ u∈physicalSites K a t, O u∈𝓝 (K.curve u)) :
    ∃ P : StationaryResolutionCube K a t 2, P.diagram.site = ![early,late] ∧
      (∀ j, P.diagram.room j ⊆ O (P.diagram.site j)) ∧
      ∃ d > P.amplitude, ∀ z : Fin 2 → ℝ, (∀ j, |z j| < d) →
        P.diagram.family.regularEdges (t,z) ∧
        ((∀ j, z j ≠ 0) → P.diagram.family.onlyJoins (t,z)) := by
  classical
  let f : Fin 2 → ℝ := ![early,late]
  have ordered : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    exact order
  have site (j : Fin 2) : f j ∈ physicalSites K a t := cover ▸ mem_range_self j
  have turn := selected.loss.in_source_turn
  obtain ⟨D,sites,rooms⟩ := sourceBumps_of_transverse_list f cover ordered.injective
    turn.2 (fun j => wall_independent_pair F (F.nonzero _ (site j)) (F.tangent _ (site j)))
    O allowed
  have da := wall_independent_pair F F.anchorNonzero F.anchorTangent
  have dt := wall_independent_pair F F.endNonzero F.endTangent
  obtain ⟨_,loc⟩ := selected.loss 1 one_pos
  have regular : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s := by
    filter_upwards [Ioo_mem_nhds loc.bracket.2.1 loc.bracket.2.2.1] with s hs ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (loc.before s ⟨hs.1.le,lt⟩).1
    · exact (loc.after s ⟨gt,hs.2.le⟩).1
  obtain ⟨d,dp,box⟩ := D.chamber_box turn da dt regular
  obtain ⟨ρ,rp,rd,emb,supp,disc,both⟩ := D.physical_resolution_below dp turn da dt regular
  let P : StationaryResolutionCube K a t 2 :=
    ⟨D,sites.symm ▸ ordered,ρ,rp,emb,supp,disc,both⟩
  refine ⟨P,sites,?_,d,rd,?_⟩
  · intro j
    change D.room j ⊆ O (D.site j)
    rw [sites]
    exact rooms j
  · intro z hz
    have h := box t (by simpa using! dp) z hz
    simp only [SourceBumps.central_amplitudes] at h
    exact ⟨h.1,h.2.2.2⟩

end
end Trefoil.OneHole.Extraction
