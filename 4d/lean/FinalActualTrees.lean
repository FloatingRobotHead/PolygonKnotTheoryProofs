import TerminalSuccessorStage
import MatchedSmoothTreeClock
import TerminalForestAssembly
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight Drawing Drawing.TreeClock Progress
noncomputable section

/-- Terminal drawings with identical signed based chord data admit a common
parametrization, an ambient planar isotopy of the incoming tree, and matching
germs on both branches at each of its marked points. -/
theorem proved_terminal_tree_matches : TerminalTreeMatches := by
  intro X Y D E tx ty intD intE same
  obtain ⟨r,C,sign,smooth,_,speed,id0,id1,_⟩ := periodic_smooth_tree_clock D E intD intE same
  have start := C.empty_stage id0 id1
  have all : Nonempty (C.Stage Finset.univ) := initial_induction D (fun s => Nonempty (C.Stage s)) start (by
    intro s k spec state
    exact state.some.successor C X.1.property Y.1.property tx ty intD intE smooth speed k spec (sign k))
  let P := all.some
  exact ⟨r,sign,C,P.toPartial,P.atZero,P.atOne,fun k => P.branches k (Finset.mem_univ k)⟩

/-- The oriented terminal classification holds for all corner resolutions. -/
theorem proved_terminal_resolutions : TerminalResolutionMatches :=
  terminal_matches_of_aligned_forests proved_terminal_tree_matches

/-- Exact-size reduction to `4*d` vertices for the manuscript invariant. -/
theorem manuscript_four_d {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) :
    Manuscript4d d v := manuscript_of_terminal_forests proved_terminal_tree_matches d v

#print axioms proved_terminal_tree_matches
#print axioms proved_terminal_resolutions
#print axioms manuscript_four_d
end
end KnotRemanence.Oriented.PullValue
