import Intrexagon.FixedReturn.PreparedFamily
import Intrexagon.FixedReturn.PreparedEndpointPerturbation
import Intrexagon.FixedReturn.PrunedComparison

/-!
# The fixed-return proof for an arbitrary knotted analytic curve

The original contact and its finite source windows are chosen first.
Uniform geometry supplies a common budget before the generic return is
fixed.  The actual prepared cuts have opposite endpoint knot statuses.
Rightward endpoint perturbations give anchored cutting planes while
preserving those statuses.  Supported cuts are restored, and the remaining
source-ordered stages are covered by the physical cone comparison.
-/

namespace Trefoil.FixedReturn
open Set OneHole.Extraction
noncomputable section

/-- Every knotted analytic curve has an embedded, cyclically inscribed
six-vertex polygon ambient isotopic to one of the two trefoil chiralities.
All fixed-return preparation and local comparison inputs are constructed
from the original analytic knot and its nontrivial knot type. -/
theorem hasTrefoilHexagon_of_knotted (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) : HasTrefoilHexagon K := by
  classical
  have nonplanar := nonplanar_of_knotted K knotted
  obtain ⟨a,ha,exposed,partners,t,turn,physical,prepare⟩ :=
    prepared_ordered_fixed_return K knotted
  obtain ⟨C⟩ := Intrexagon.contact_windows_exist K turn
  obtain ⟨η,positive,_,_,compare⟩ :=
    contact_windows_prepared_opposite K nonplanar exposed turn.2 C
  obtain ⟨f,inTurn,near,generic,n,W,site,rooms,physicalSites,ordered,close,apart,
    ⟨graphs⟩,clear,opposite⟩ := prepare η positive
  obtain ⟨W',planes,newGraphs,narrowed,hits,_,_,motion,newClear,_⟩ :=
    W.exists_anchored_narrowing site rooms apart graphs clear generic nonplanar partners
  have newClose (i:Fin n) : |W'.left i-site i|<η ∧ |W'.right i-site i|<η := by
    have left := abs_lt.mp (close i).1
    have right := abs_lt.mp (close i).2
    refine ⟨abs_lt.mpr ⟨?_,?_⟩,?_⟩
    · linarith [(narrowed i).1]
    · linarith [(narrowed i).2.1]
    · rw [(narrowed i).2.2]
      exact (close i).2
  have startSame : W'.prefixTrace K.curve 0=W.prefixTrace K.curve 0 := by
    simp only [OrderedWindows.prefixTrace_zero]
  have newOpposite :
      (IsUnknot (W'.prefixTrace K.curve 0) ∧ ¬IsUnknot (W'.prefixTrace K.curve n)) ∨
      (¬IsUnknot (W'.prefixTrace K.curve 0) ∧ IsUnknot (W'.prefixTrace K.curve n)) := by
    rcases opposite with ⟨yes,no⟩|⟨no,yes⟩
    · exact Or.inl ⟨by simpa only [startSame] using yes,
        fun newUnknot => no (motion.trans newUnknot)⟩
    · exact Or.inr ⟨by simpa only [startSame] using no,motion.symm.trans yes⟩
  apply compare f near (generic.no_contact inTurn.2) generic.partners
    n W' site physicalSites ordered newClose rooms apart newGraphs planes hits
  · intro i collision
    obtain ⟨v,hv,w,hw,crossing⟩ := collision
    exact disjoint_left.mp (newClear i)
      ⟨v,Ioo_subset_Icc_self hv,rfl⟩ ⟨w,Ioo_subset_Icc_self hw,crossing.symm⟩
  · exact newOpposite

/-- The project's original public main statement, proved through the
fixed-return construction. -/
theorem mainClaim : MainClaim := hasTrefoilHexagon_of_knotted

end
end Trefoil.FixedReturn
