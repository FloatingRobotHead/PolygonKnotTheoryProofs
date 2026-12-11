import TrexagonPreparedTransition

open Trefoil Trefoil.OneHole.Extraction

#print ShortcutTransition
#print PreparedTransition
#print ContactRuling
#print FullLineTracking

#check ShortcutTransition.contact
#check ShortcutTransition.selected
#check fixed_ruling_cases
#check fixed_ruling_rank_three
#check hexagon_of_selected_ruling
#check PreparedTransition.hexagon
#check exists_prepared_transition
#check prepared_main_claim
#check prepared_circle_claim
#check prepared_manuscript_claim

#print axioms ShortcutTransition.contact
#print axioms ShortcutTransition.selected
#print axioms fixed_ruling_cases
#print axioms fixed_ruling_rank_three
#print axioms hexagon_of_selected_ruling
#print axioms PreparedTransition.hexagon
#print axioms exists_prepared_transition
#print axioms prepared_main_claim
#print axioms prepared_circle_claim
#print axioms prepared_manuscript_claim

example : MainClaim := prepared_main_claim
example : Manuscript.CircleClaim := prepared_circle_claim
example : Manuscript.ManuscriptClaim := prepared_manuscript_claim
