import CurvedModelCoordinates

/-!
# The three positive piercing equations give the existing trefoil chamber

The hypotheses below are only positive barycentric incidence equations.  They
do not themselves assert transversality.  The affine independence of A,R,F,B
is supplied explicitly.  No coordinate equivalence is constructed.
-/

namespace Trefoil.ThreePiercingChamber
open OneHole.Extraction.CurvedModel
noncomputable section

/-- A point of the open segment PQ is a strictly positive barycentric
combination of the three triangle vertices A,B,C. -/
structure PositiveIncidence (P Q A B C : Space) where
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  p_pos : 0 < p
  q_pos : 0 < q
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  segment_sum : p + q = 1
  triangle_sum : a + b + c = 1
  incidence : p • P + q • Q = a • A + b • B + c • C

private theorem first_two_coefficients_zero {A R F B : Space}
    (ind : LinearIndependent ℝ ![A-B,R-B,F-B])
    (a r f b : ℝ) (mass : a+r+f+b=0)
    (relation : a • A+r • R+f • F+b • B=0) : a=0 ∧ r=0 := by
  have beq : b=-(a+r+f) := by linarith
  have zero : a • (A-B)+r • (R-B)+f • (F-B)=0 := by
    calc
      _ = a • A+r • R+f • F+b • B := by rw [beq]; module
      _ = 0 := relation
  have kill := Fintype.linearIndependent_iff.mp ind ![a,r,f]
    (by simpa [Fin.sum_univ_three] using zero)
  exact ⟨by simpa using kill 0,by simpa using kill 1⟩

/-- The three cyclic positive piercings produce exactly the existing
`CurvedModel.Chamber`, with affine independence as the explicit geometric
hypothesis.  The incidences are FB through AEL, AE through LRF, LR through FBA. -/
theorem chamber_of_positive_incidences {A E L R F B : Space}
    (first : PositiveIncidence F B A E L)
    (second : PositiveIncidence A E L R F)
    (third : PositiveIncidence L R F B A)
    (ind : LinearIndependent ℝ ![A-B,R-B,F-B]) :
    Nonempty (Chamber A E L R F B) := by
  -- Divide the third incidence by its positive coefficient of B.
  let z : ℝ := third.b⁻¹
  have zp : 0<z := inv_pos.mpr third.b_pos
  have zb : z*third.b=1 := inv_mul_cancel₀ third.b_pos.ne'
  let dL := z*third.p
  let l := z*third.c
  let q := z*third.q
  let u := z*third.a
  have dLp : 0<dL := mul_pos zp third.p_pos
  have lp : 0<l := mul_pos zp third.c_pos
  have qp : 0<q := mul_pos zp third.q_pos
  have up : 0<u := mul_pos zp third.a_pos
  have lsum : 1+l-q+u=dL := by
    dsimp only [l,q,u,dL]
    linear_combination z * third.triangle_sum - z * third.segment_sum - zb
  have lraw : dL • L+q • R=u • F+B+l • A := by
    have h := congrArg (fun V : Space => z • V) third.incidence
    simp only [smul_add,smul_smul] at h
    change dL • L+q • R=u • F+(z*third.b) • B+l • A at h
    simpa only [zb,one_smul] using h
  have lcoord : dL • L=l • A+(-q) • R+u • F+B := by
    calc
      _ = (dL • L+q • R)-q • R := by module
      _ = (u • F+B+l • A)-q • R := by rw [lraw]
      _ = _ := by module

  -- Substitute that row into the second incidence, normalizing B to one.
  let m := dL/second.a
  have mp : 0<m := div_pos dLp second.a_pos
  have ma : m*second.a=dL := div_mul_cancel₀ _ second.a_pos.ne'
  let dE := m*second.q
  let r := m*second.p-l
  let s := m*second.b-q
  let t := u+m*second.c
  have dEp : 0<dE := mul_pos mp second.q_pos
  have tp : 0<t := add_pos up (mul_pos mp second.c_pos)
  have height : u<t := by
    dsimp only [t]
    linarith [mul_pos mp second.c_pos]
  have esum : 1-r+s+t=dE := by
    dsimp only [r,s,t,dE]
    linear_combination lsum + m * second.triangle_sum - m * second.segment_sum - ma
  have eraw : (m*second.p) • A+dE • E=
      dL • L+(m*second.b) • R+(m*second.c) • F := by
    have h := congrArg (fun V : Space => m • V) second.incidence
    simp only [smul_add,smul_smul] at h
    change (m*second.p) • A+dE • E=
      (m*second.a) • L+(m*second.b) • R+(m*second.c) • F at h
    simpa only [ma] using h
  have ecoord : dE • E=(-r) • A+s • R+t • F+B := by
    calc
      _ = ((m*second.p) • A+dE • E)-(m*second.p) • A := by module
      _ = (dL • L+(m*second.b) • R+(m*second.c) • F)-
          (m*second.p) • A := by rw [eraw]
      _ = _ := by rw [lcoord]; dsimp only [r,s,t]; module

  -- The first incidence now supplies two scalar equations, by independence.
  let β := first.b/dE
  let γ := first.c/dL
  have βp : 0<β := div_pos first.b_pos dEp
  have γp : 0<γ := div_pos first.c_pos dLp
  have βdE : β*dE=first.b := div_mul_cancel₀ _ dEp.ne'
  have γdL : γ*dL=first.c := div_mul_cancel₀ _ dLp.ne'
  have mixed : first.a • A+β • ((-r) • A+s • R+t • F+B)+
      γ • (l • A+(-q) • R+u • F+B)=first.p • F+first.q • B := by
    rw [←ecoord,←lcoord,smul_smul,smul_smul,βdE,γdL]
    exact first.incidence.symm
  have mass : (first.a-β*r+γ*l)+(β*s-γ*q)+(β*t+γ*u-first.p)+
      (β+γ-first.q)=0 := by
    linear_combination β * esum + γ * lsum + βdE + γdL +
      first.triangle_sum - first.segment_sum
  have relation : (first.a-β*r+γ*l) • A+(β*s-γ*q) • R+
      (β*t+γ*u-first.p) • F+(β+γ-first.q) • B=0 := by
    calc
      _ = (first.a • A+β • ((-r) • A+s • R+t • F+B)+
        γ • (l • A+(-q) • R+u • F+B))-(first.p • F+first.q • B) := by module
      _ = 0 := sub_eq_zero.mpr mixed
  obtain ⟨ha,hr⟩ := first_two_coefficients_zero ind _ _ _ _ mass relation
  have rbal : β*r=first.a+γ*l := by linarith
  have sbal : β*s=γ*q := by linarith
  have rp : 0<r := (mul_pos_iff_of_pos_left βp).mp (by
    rw [rbal]
    exact add_pos first.a_pos (mul_pos γp lp))
  have sp : 0<s := (mul_pos_iff_of_pos_left βp).mp (by
    rw [sbal]
    exact mul_pos γp qp)
  have gap : β*(r*q-s*l)=first.a*q := by
    calc
      _ = (β*r)*q-(β*s)*l := by ring
      _ = (first.a+γ*l)*q-(γ*q)*l := by rw [rbal,sbal]
      _ = _ := by ring
  have cross : s*l<r*q := sub_pos.mp
    ((mul_pos_iff_of_pos_left βp).mp (by
      rw [gap]
      exact mul_pos first.a_pos qp))
  refine ⟨⟨r,s,t,l,q,u,rp,sp,tp,lp,qp,up,cross,height,?_,?_,?_,?_⟩⟩
  · rw [esum]
    exact dEp
  · rw [lsum]
    exact dLp
  · rw [esum]
    exact ecoord
  · rw [lsum]
    exact lcoord

end
end Trefoil.ThreePiercingChamber
