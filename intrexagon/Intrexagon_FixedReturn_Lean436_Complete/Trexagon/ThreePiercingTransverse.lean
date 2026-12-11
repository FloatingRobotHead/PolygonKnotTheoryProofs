import ThreePiercingChamber

/-!
# The transverse third piercing supplies the affine frame

`LinearIndependent ℝ ![F-A,B-A,R-L]` states that triangle FBA is
nondegenerate and its plane is transverse to the direction of segment LR.
Only this third piercing needs an explicit transversality hypothesis.
-/

namespace Trefoil.ThreePiercingChamber
open OneHole.Extraction.CurvedModel
noncomputable section

theorem frame_independent_of_transverse_incidence {A L R F B : Space}
    (third : PositiveIncidence L R F B A)
    (transverse : LinearIndependent ℝ ![F-A,B-A,R-L]) :
    LinearIndependent ℝ ![A-B,R-B,F-B] := by
  have qeq : third.q=1-third.p := by linarith [third.segment_sum]
  have ceq : third.c=1-third.a-third.b := by linarith [third.triangle_sum]
  have rrow : R-B=third.a • (F-A)+(third.b-1) • (B-A)+third.p • (R-L) := by
    calc
      _ = (third.a • (F-A)+(third.b-1) • (B-A)+third.p • (R-L))+
          ((third.p • L+third.q • R)-
            (third.a • F+third.b • B+third.c • A)) := by
        rw [qeq,ceq]
        module
      _ = _ := by rw [third.incidence]; simp
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have original : w 0 • (A-B)+w 1 • (R-B)+w 2 • (F-B)=0 := by
    simpa [Fin.sum_univ_three] using hw
  have relation : (w 1*third.a+w 2) • (F-A)+
      (-w 0+w 1*(third.b-1)-w 2) • (B-A)+(w 1*third.p) • (R-L)=0 := by
    calc
      _ = w 0 • (A-B)+w 1 • (R-B)+w 2 • (F-B) := by rw [rrow]; module
      _ = 0 := original
  have kill := Fintype.linearIndependent_iff.mp transverse
    ![w 1*third.a+w 2,-w 0+w 1*(third.b-1)-w 2,w 1*third.p]
    (by simpa [Fin.sum_univ_three] using relation)
  have wp : w 1*third.p=0 := by simpa using kill 2
  have w1 : w 1=0 := (mul_eq_zero.mp wp).resolve_right third.p_pos.ne'
  have w2 : w 2=0 := by simpa [w1] using kill 0
  have w0 : w 0=0 := by simpa [w1,w2] using kill 1
  fin_cases i <;> simp [w0,w1,w2]

/-- The three positive cyclic incidence equations and transversality of LR
through triangle FBA supply the existing trefoil chamber. -/
theorem chamber_of_transverse_incidences {A E L R F B : Space}
    (first : PositiveIncidence F B A E L)
    (second : PositiveIncidence A E L R F)
    (third : PositiveIncidence L R F B A)
    (transverse : LinearIndependent ℝ ![F-A,B-A,R-L]) :
    Nonempty (Chamber A E L R F B) :=
  chamber_of_positive_incidences first second third
    (frame_independent_of_transverse_incidence third transverse)

end
end Trefoil.ThreePiercingChamber
