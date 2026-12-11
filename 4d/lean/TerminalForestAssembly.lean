import TerminalForestEndpoint
import TerminalGermDisk
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight Progress
noncomputable section

/-- A parametrized planar forest match, including its marked and seam germs,
classifies all corresponding spatial resolution corners of the terminal words. -/
theorem terminal_matches_of_aligned_forests (trees : TerminalTreeMatches) : TerminalResolutionMatches := by
  apply matches_from_interior
  intro X Y D E tx ty intD intE sh
  obtain ⟨φ,sign,C,P,g⟩ := trees X Y D E tx ty intD intE sh
  obtain ⟨K,chart,subset,old,new,disk⟩ := P.terminal_disk_of_germs X.1.property Y.1.property tx ty intD intE g
  exact ⟨φ,fun p q eq => D.compare_terminal_after_motion E X.1.property Y.1.property tx ty
    intD sign C K subset old new P.H (.refl _) zero_lt_one disk p q eq⟩

/-- The strand-pull, crossing-switch, arbitrary resolution height and
exterior-arc geometry are discharged. A planar forest match implies the
manuscript result in every degree and coefficient group. -/
theorem manuscript_of_terminal_forests (trees : TerminalTreeMatches)
    {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Manuscript4d d v :=
  manuscript_of_resolution_geometry d v proved_resolution_pulls (terminal_matches_of_aligned_forests trees)

#print axioms terminal_matches_of_aligned_forests
#print axioms manuscript_of_terminal_forests
end
end KnotRemanence.Oriented.PullValue
