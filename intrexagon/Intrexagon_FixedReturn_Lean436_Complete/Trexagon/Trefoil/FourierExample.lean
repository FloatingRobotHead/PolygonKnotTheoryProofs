import TrexagonCompat
import Trefoil.FourierMesh
import Trefoil.Polygon

namespace Trefoil.FourierMesh.Example
open Real
noncomputable section

def seriesX : List Harmonic := [
  ⟨1, 3/10, -2/5⟩,
  ⟨2, 2, 0⟩,
  ⟨5, 3/10, -2/5⟩]

def seriesY : List Harmonic := [
  ⟨1, -2/5, -3/10⟩,
  ⟨2, 0, 2⟩,
  ⟨5, 2/5, 3/10⟩]

def seriesZ : List Harmonic := [
  ⟨1, -33/20, 99/80⟩,
  ⟨2, -3/5, 7/40⟩,
  ⟨3, 17/10, 51/40⟩,
  ⟨4, 0, 9/4⟩,
  ⟨5, -11/500, 117/2000⟩,
  ⟨6, 24/25, -7/25⟩,
  ⟨7, -1/20, -3/80⟩,
  ⟨9, 11/250, -117/1000⟩,
  ⟨10, -9/25, 21/200⟩,
  ⟨13, -11/500, 117/2000⟩]

def phaseCos (t : ℝ) := (3*cos (3*t)-4*sin (3*t))/5
def phaseSin (t : ℝ) := (4*cos (3*t)+3*sin (3*t))/5
def X (t : ℝ) := (2+phaseCos t)*cos (2*t)
def Y (t : ℝ) := (2+phaseCos t)*sin (2*t)
def Z (t : ℝ) := X t*Y t+(Y t)^2*phaseSin t

private def cpoly (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cpoly x (n+1)-cpoly x n

private def spoly (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => y
  | n+2 => 2*x*spoly x y (n+1)-spoly x y n

private theorem multiple (t : ℝ) : ∀ k : ℕ,
    cos (k*t)=cpoly (cos t) k ∧ sin (k*t)=spoly (cos t) (sin t) k
  | 0 => by simp [cpoly,spoly]
  | 1 => by simp [cpoly,spoly]
  | n+2 => by
    obtain ⟨c,s⟩ := multiple t n
    obtain ⟨c',s'⟩ := multiple t (n+1)
    have cstep := Real.cos_add (↑(n+1)*t) t
    have cback := Real.cos_sub (↑(n+1)*t) t
    have sstep := Real.sin_add (↑(n+1)*t) t
    have sback := Real.sin_sub (↑(n+1)*t) t
    have plus : (↑(n+1):ℝ)*t+t=(↑(n+2):ℝ)*t := by push_cast; ring
    have minus : (↑(n+1):ℝ)*t-t=(n:ℝ)*t := by push_cast; ring
    rw [plus] at cstep sstep
    rw [minus] at cback sback
    constructor
    · rw [cpoly,←c,←c']; linarith only [cstep,cback]
    · rw [spoly,←s,←s']; linarith only [sstep,sback]

set_option maxHeartbeats 3000000 in
theorem exact_expansion (t : ℝ) :
    value seriesX t=X t ∧ value seriesY t=Y t ∧ value seriesZ t=Z t := by
  have cs := Real.sin_sq_add_cos_sq t
  have ⟨c2,s2⟩ := multiple t 2
  have ⟨c3,s3⟩ := multiple t 3
  have ⟨c4,s4⟩ := multiple t 4
  have ⟨c5,s5⟩ := multiple t 5
  have ⟨c6,s6⟩ := multiple t 6
  have ⟨c7,s7⟩ := multiple t 7
  have ⟨c8,s8⟩ := multiple t 8
  have ⟨c9,s9⟩ := multiple t 9
  have ⟨c10,s10⟩ := multiple t 10
  have ⟨c11,s11⟩ := multiple t 11
  have ⟨c12,s12⟩ := multiple t 12
  have ⟨c13,s13⟩ := multiple t 13
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 c13 s13
  have square : sin t^2 = 1-cos t^2 := by linarith
  have cube : sin t^3 = sin t*(1-cos t^2) := by rw [←square]; ring
  have fourth : sin t^4 = (1-cos t^2)^2 := by rw [←square]; ring
  have fifth : sin t^5 = sin t*(1-cos t^2)^2 := by rw [←square]; ring
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [seriesX,seriesY,seriesZ,value,Z,X,Y,phaseCos,phaseSin,c2,s2,c3,s3,c4,s4,
      c5,s5,c6,s6,c7,s7,c8,s8,c9,s9,c10,s10,c11,s11,c12,s12,c13,s13,cpoly,spoly] <;>
    ring_nf <;> simp only [fifth,fourth,cube,square] <;> ring

theorem mesh_1244 (p : List Harmonic) (hp : p=seriesX ∨ p=seriesY ∨ p=seriesZ)
    (offset q u : ℝ) (hu : u∈Set.Icc 0 1) :
    let a := offset+2*arctan q
    let b := offset+2*arctan (q+1/311)
    |value p ((1-u)*a+u*b)-((1-u)*value p a+u*value p b)| < 1/1000 := by
  apply (rational_cell_error p offset q 311 (by decide) u hu).trans_lt
  rcases hp with rfl|rfl|rfl <;>
    norm_num [amplitude,differentiate,seriesX,seriesY,seriesZ,abs_div]

theorem half_angle (q : ℝ) :
    cos (2*arctan q)=(1-q^2)/(1+q^2) ∧ sin (2*arctan q)=2*q/(1+q^2) := by
  have h := Real.sq_sqrt (show 0≤1+q^2 by positivity)
  have nz : Real.sqrt (1+q^2)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  constructor
  · rw [Real.cos_two_mul,Real.cos_arctan,div_pow,h]; field_simp <;> ring
  · rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    calc _ = 2*q/(Real.sqrt (1+q^2))^2 := by ring
         _ = _ := by rw [h]

def sampleAngle : Fin 6 → ℝ :=
  ![0,2*arctan (2/5),2*arctan (1/5)+π/2,2*arctan (3/5)+π/2,
    2*arctan (2/5)+π,2*arctan (1/5)+π+π/2]

def vertices : Fin 6 → Trefoil.Cone.Point :=
  ![(13/5,0,0),
    (5011553/102555745,20535144/20511149,-1022149114240848888/51303143564793010945),
    (-3735053/1856465,-753288/371293,9390871156267272/1514375532961265),
    (4522973/7099285,-1348464/1419857,-6900695711927472/49522890164529685),
    (14987427/102555745,61411896/20511149,54037211498817196104/51303143564793010945),
    (-1493807/1856465,-301272/371293,475376952323784/1514375532961265)]

set_option maxRecDepth 10000 in
theorem vertices_on_curve (i : Fin 6) :
    vertices i=(X (sampleAngle i),Y (sampleAngle i),Z (sampleAngle i)) := by
  simp only [Z,X,Y,phaseSin,phaseCos,Real.cos_two_mul,Real.sin_two_mul,
    Real.cos_three_mul,Real.sin_three_mul]
  fin_cases i <;> norm_num [vertices,sampleAngle,Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two,Real.cos_add_pi,Real.sin_add_pi,
    (half_angle (2/5)).1,(half_angle (2/5)).2,(half_angle (1/5)).1,(half_angle (1/5)).2,
    (half_angle (3/5)).1,(half_angle (3/5)).2]

set_option maxRecDepth 10000 in
theorem hexagon_embedded : Function.Injective (Trefoil.polygonMap (Trefoil.Cone.toSpace ∘ vertices)) := by
  apply Trefoil.Cone.GeneralPosition.embedded
  have v0 : vertices 0=(13/5,0,0) := rfl
  have v1 : vertices 1=(5011553/102555745,20535144/20511149,-1022149114240848888/51303143564793010945) := rfl
  have v2 : vertices 2=(-3735053/1856465,-753288/371293,9390871156267272/1514375532961265) := rfl
  have v3 : vertices 3=(4522973/7099285,-1348464/1419857,-6900695711927472/49522890164529685) := rfl
  have v4 : vertices 4=(14987427/102555745,61411896/20511149,54037211498817196104/51303143564793010945) := rfl
  have v5 : vertices 5=(-1493807/1856465,-301272/371293,475376952323784/1514375532961265) := rfl
  constructor <;> norm_num [v0,v1,v2,v3,v4,v5,Trefoil.Cone.orient,Prod.fst_sub,Prod.snd_sub]

end
end Trefoil.FourierMesh.Example
