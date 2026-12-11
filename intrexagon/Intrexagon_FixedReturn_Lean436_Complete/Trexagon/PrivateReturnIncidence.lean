import TrexagonCompat
import SingleContactPrivateLoops
import SplitBandCoreClearance

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private core_pullback core_point_ne from SplitBandCoreClearance
noncomputable section

theorem crossing_endpoints_off_return_line {A B P Q V : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hit : edge P Q v=edge A B w)
    (ind : LinearIndependent ℝ ![V,Q-P,B-A]) :
    (∀q : ℝ,P≠edge A B q) ∧ (∀q : ℝ,Q≠edge A B q) := by
  have relation : P+v • (Q-P)=A+w • (B-A) := by
    convert! hit using 1 <;> unfold edge <;> module
  constructor
  · intro q eq
    have zero : (0:ℝ) • V+v • (Q-P)+(q-w) • (B-A)=0 := by
      calc
        _ = (P+v • (Q-P))-(A+w • (B-A)) := by rw [eq];unfold edge;module
        _ = 0 := sub_eq_zero.mpr relation
    have all := Fintype.linearIndependent_iff.mp ind ![0,v,q-w]
      (by simpa [Fin.sum_univ_three] using! zero)
    exact hv.1.ne' (all 1)
  · intro q eq
    have zero : (0:ℝ) • V+(v-1) • (Q-P)+(q-w) • (B-A)=0 := by
      calc
        _ = (P+v • (Q-P))-(A+w • (B-A)) := by rw [eq];unfold edge;module
        _ = 0 := sub_eq_zero.mpr relation
    have all := Fintype.linearIndependent_iff.mp ind ![0,v-1,q-w]
      (by simpa [Fin.sum_univ_three] using! zero)
    exact (sub_ne_zero.mpr hv.2.ne) (all 1)

theorem return_chord_meets_private_loops_ends (K : AnalyticKnot)
    {a l r b v w : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (hv : v∈Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (ind : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    (regular : ¬contact K a b) :
    ∀ q∈Icc (0:ℝ) 1,
      (edge (K.curve a) (K.curve b) q∈closedArc K a l → q=0) ∧
      (edge (K.curve a) (K.curve b) q∈closedArc K r b → q=1) := by
  have ba := curve_distinct_short K (al.trans (lr.trans rb)) span
  obtain ⟨leftOff,rightOff⟩ := crossing_endpoints_off_return_line hv hit ind
  intro q hq
  constructor
  · intro member
    by_contra nq
    have na := core_point_ne ba nq
    rcases member with ⟨s,hs,eq⟩|⟨u,hu,eq⟩
    · have sa : a<s := lt_of_le_of_ne hs.1 (by
        intro same
        exact na (eq.symm.trans (congrArg K.curve same.symm)))
      have sb : s<b := hs.2.trans_lt (lr.trans rb)
      have q1 : q<1 := lt_of_le_of_ne hq.2 (by
        intro same
        rw [same] at eq
        exact curve_distinct_short K sb (by linarith [hs.1]) (by simpa [edge] using! eq.symm))
      exact regular ⟨s,⟨sa,sb⟩,q,⟨lt_of_le_of_ne hq.1 (Ne.symm nq),q1⟩,eq⟩
    · have flip : edge (K.curve a) (K.curve l) (1-u)=edge (K.curve l) (K.curve a) u := by
        unfold edge;module
      by_cases zero : 1-u=0
      · rw [←flip,zero] at eq
        exact na (by simpa [edge] using! eq.symm)
      · exact leftOff _ (core_pullback zero (flip.trans eq))
  · intro member
    by_contra nq
    have rev : edge (K.curve a) (K.curve b) q=edge (K.curve b) (K.curve a) (1-q) := by
      unfold edge;module
    have nb : edge (K.curve a) (K.curve b) q≠K.curve b :=
      rev ▸ core_point_ne ba.symm (sub_ne_zero.mpr (Ne.symm nq))
    rcases member with ⟨s,hs,eq⟩|⟨u,hu,eq⟩
    · have sa : a<s := (al.trans lr).trans_le hs.1
      have sb : s<b := lt_of_le_of_ne hs.2 (by
        intro same
        exact nb (eq.symm.trans (congrArg K.curve same)))
      have q0 : 0<q := lt_of_le_of_ne hq.1 (by
        intro same
        rw [←same] at eq
        exact curve_distinct_short K sa (by linarith [hs.2]) (by simpa [edge] using! eq))
      exact regular ⟨s,⟨sa,sb⟩,q,⟨q0,lt_of_le_of_ne hq.2 nq⟩,eq⟩
    · by_cases zero : u=0
      · rw [zero] at eq
        exact nb (by simpa [edge] using! eq.symm)
      · have point := core_pullback zero (eq.trans rev)
        apply rightOff (1-(1-q)/u)
        calc
          K.curve r=edge (K.curve b) (K.curve a) ((1-q)/u) := point
          _ = _ := by unfold edge;module

theorem localized_private_return_incidence {K : AnalyticKnot} {a t i ε : ℝ}
    {E : Event K} (loc : LocalizedLoss K a t i ε E) :
    ∀ q∈Icc (0:ℝ) 1,
      (edge (K.curve E.a) (K.curve E.b) q∈closedArc K E.a (E.D.cut i).1 → q=0) ∧
      (edge (K.curve E.a) (K.curve E.b) q∈closedArc K (E.D.cut i).2 E.b → q=1) := by
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  obtain ⟨_,v,hv,w,_,hit⟩ := loc.active.2
  apply return_chord_meets_private_loops_ends K al (li.trans ir)
    (rL.trans (E.times.2.1.trans E.times.2.2.1))
    (E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)) hv hit
    (E.D.transverse i loc.active.1 E.b loc.active.2)
  simpa only [show E.a=a from loc.anchor] using! loc.regular.2

end
end Trefoil.OneHole.Extraction
