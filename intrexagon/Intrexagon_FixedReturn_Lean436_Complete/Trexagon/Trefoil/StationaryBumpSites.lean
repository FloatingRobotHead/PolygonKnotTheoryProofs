import TrexagonCompat
import Trefoil.BumpedShortcut
import TrexagonProofBlocks

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section

theorem ContactRuling.stationary_source_bumps {K : AnalyticKnot} {a t : ℝ} (R : ContactRuling K a t)
    (fixed : FixedFocalHits R.tracking) (turn : t<a+1) (O : ℝ → Set Space)
    (allowed : ∀ i∈physicalSites K a t, O i∈𝓝 (K.curve i)) :
    ∃ n, ∃ D : SourceBumps K a t n, StrictMono D.site ∧ ∀ j, D.room j⊆O (D.site j) := by
  classical
  let S := (finite_physicalSites K a t).toFinset
  let n := S.card
  let f := S.orderEmbOfFin (k:=n) rfl
  have cover : range f=physicalSites K a t := by
    rw [Finset.range_orderEmbOfFin]; exact Set.Finite.coe_toFinset _
  have site (j : Fin n) : f j∈physicalSites K a t := cover ▸ mem_range_self j
  have transverse (j : Fin n) : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve (f j)] := by
    obtain ⟨hs,x,_,atX⟩ := site j
    exact R.stationary_line_transverse fixed ⟨hs.1.le,(hs.2.trans turn).le⟩ atX
  let chart (j : Fin n) := (chordHeightSite_of_transverse (site j) (transverse j)).some
  let center (j : Fin n) := K.curve (f j)
  have inj : Function.Injective center := by
    intro j k eq
    rcases lt_trichotomy (f j) (f k) with lt|same|gt
    · exact False.elim (curve_distinct_short K lt (by linarith [(site j).1.1,(site k).1.2]) eq.symm)
    · exact f.injective same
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
  refine ⟨n,⟨f,cover,f.injective,chart,bump,fun j _ h => (cutWindow j h).1,?_,room,fun _ => isOpen_ball,
    ?_,d,dp,?_,fun j _ h => (cutWindow j h).2⟩,f.strictMono,fun j _ h => (contained j h).2⟩
  · intro j
    change f j+outside j<t
    have h := min_le_right (e j) ((t-f j)/2)
    dsimp [outside]; linarith [(site j).1.2]
  · intro j k ne
    exact (apart (mem_range_self j) (mem_range_self k) (inj.ne ne)).mono
      (fun _ h => (contained j h).1) (fun _ h => (contained k h).1)
  · intro j; exact ball_subset_ball (by dsimp [d]; linarith)

end
end Trefoil.OneHole.Extraction
