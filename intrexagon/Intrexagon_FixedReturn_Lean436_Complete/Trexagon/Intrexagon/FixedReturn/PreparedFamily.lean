import Intrexagon.FixedReturn.PreparationScale
import Intrexagon.FixedReturn.PreparationOrdered

/-!
# The actual prepared ordered family at a fixed generic return

This adapter assembles the existing localized edits, their source ordering,
their private graph data, and the fixed-return status comparison.  All of
these objects are obtained from an arbitrary knotted analytic curve.  No
ordered replacement process or change of knot status is supplied as a
separate premise.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

/-- Restrict the terminal range of private graph data without changing its
height, radius, original cut, or private room. -/
def graphCutData_restrict_terminal
    {K : AnalyticKnot} {a b f u : ℝ} {room : Set Space} {cut : ℝ×ℝ}
    (G : Intrexagon.GraphCutData K a b u room cut) (fb : f≤b) :
    Intrexagon.GraphCutData K a f u room cut where
  height := G.height
  radius := G.radius
  positive := G.positive
  increasing := G.increasing
  near := G.near
  support := G.support
  retained := fun s hs outside => G.retained s ⟨hs.1,hs.2.trans fb⟩ outside

/-- An arbitrary knotted analytic curve supplies actual source-ordered
private cuts at a generic fixed return.  Their finished closed chords miss
that return and the initial and completed traces have opposite knot
statuses.  Every endpoint can satisfy a source budget chosen after the
original transition and its physical contact set have been fixed. -/
theorem prepared_ordered_fixed_return (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) :
    ∃a∈Ico (0:ℝ) 1, Exposed K a ∧
      (Intrexagon.obstructedSecants K a).Countable ∧
    ∃t∈Ioo a (a+1), contact K a t ∧
      ∀η>(0:ℝ), ∃f∈Ioo a (a+1), |f-t|<η ∧ ReturnCenter K a f ∧
      ∃(n:ℕ) (W:OrderedWindows a f n) (site:Fin n→ℝ) (rooms:Fin n→Set Space),
        (∀i,site i∈physicalSites K a t) ∧ StrictMono site ∧
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) ∧
        Pairwise (fun i j => Disjoint (rooms i) (rooms j)) ∧
        Nonempty (∀i,Intrexagon.GraphCutData K a f (site i) (rooms i) (W.left i,W.right i)) ∧
        (∀i,Disjoint (chordTrace K.curve (W.left i) (W.right i)) (chordTrace K.curve a f)) ∧
        ((IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
          (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) := by
  classical
  obtain ⟨a,ha,exposed,partners,t,turn,physical,i,site,prepared⟩ :=
    prepared_fixed_return_source_close K knotted
  refine ⟨a,ha,exposed,partners,t,turn,physical,?_⟩
  intro η positive
  obtain ⟨ε,E,f,loc,graphs,inInterval,near,generic,regular,close,opposite⟩ := prepared η positive
  have anchor : E.a=a := loc.anchor
  subst a
  let W := E.D.orderedWindows f inInterval.1
  let sites := E.D.orderedSite
  let rooms (j:Fin E.D.sites.card) := E.D.room (sites j)
  have short : E.R<E.a+1 := E.times.2.2.2.2.2
  have inTurn : f∈Ioo E.a (E.a+1) :=
    ⟨E.times.1.trans inInterval.1,inInterval.2.trans short⟩
  refine ⟨f,inTurn,near,generic,E.D.sites.card,W,sites,rooms,?_,
    E.D.orderedSite_strictMono,?_,?_,?_,?_,?_⟩
  · intro j
    exact (loc.sites (sites j)).mp (E.D.orderedSite_mem j)
  · intro j
    exact close _ (E.D.orderedSite_mem j)
  · intro j k different
    exact E.D.apart (E.D.orderedSite_mem j) (E.D.orderedSite_mem k)
      (fun equal => different (E.D.orderedSite.injective equal))
  · exact ⟨fun j => graphCutData_restrict_terminal
      (Classical.choice (graphs _ (E.D.orderedSite_mem j))) inInterval.2.le⟩
  · intro j
    apply (E.D.orderedWindows_finished_chords_clear ha short f inInterval.1 inInterval.2.le regular).mono_left
    intro Y onChord
    exact mem_iUnion₂.mpr ⟨j,j.isLt,onChord⟩
  · simpa only [W,E.D.orderedWindows_prefix_zero,E.D.orderedWindows_prefix_all] using opposite

end
end Trefoil.FixedReturn
