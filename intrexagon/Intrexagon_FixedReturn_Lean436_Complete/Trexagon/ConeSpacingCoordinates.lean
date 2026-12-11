import TrexagonCompat
import ConeProjectiveSpacing
import StationaryConeSampling

namespace Trefoil.Cone
open Set

noncomputable section

structure RailPlacement where
  s : ℝ
  k : ℝ
  positive : 0 < k
  slab : ∀ x ∈ Icc (0:ℝ) 3, 0 < 1+s*x

namespace RailPlacement

def den (P : RailPlacement) (x : ℝ) := 1+P.s*x
def X (P : RailPlacement) (x : ℝ) := P.k*x/P.den x
def Y (P : RailPlacement) (x y : ℝ) := y/P.den x
def Z (P : RailPlacement) (p z : ℝ) := z/P.k
def map (P : RailPlacement) (p : ℝ) := perspective P.s P.k (P.den p/P.k)

theorem increasing (P : RailPlacement) : StrictMonoOn P.X (Icc 0 3) := by
  intro a ha b hb lt
  apply (div_lt_div_iff₀ (P.slab a ha) (P.slab b hb)).mpr
  try dsimp [den]
  nlinarith only [mul_pos P.positive (sub_pos.mpr lt)]

theorem zero (P : RailPlacement) : P.X 0 = 0 := by simp [X,den]

theorem exists_for {b c d : ℝ} (b0 : 0<b) (bc : b<c) (cd : c<d) :
    ∃ (P : RailPlacement) (u : ℝ), u∈Ioo (0:ℝ) 2 ∧ P.X u=b ∧ P.X 2=c ∧ P.X 3=d := by
  have c0 := b0.trans bc
  have d0 := c0.trans cd
  let s := (3*c-2*d)/(6*(d-c))
  let k := c*d/(6*(d-c))
  have k0 : 0<k := div_pos (mul_pos c0 d0) (mul_pos (by norm_num) (sub_pos.mpr cd))
  have at3 : 1+s*3=c/(2*(d-c)) := by dsimp [s]; field_simp [sub_ne_zero.mpr cd.ne'] <;> ring
  have pos3 : 0<1+s*3 := at3 ▸ div_pos c0 (mul_pos (by norm_num) (sub_pos.mpr cd))
  let P : RailPlacement := ⟨s,k,k0,fun x hx => by
    rcases le_total 0 s with sp | sn
    · linarith only [mul_nonneg sp hx.1]
    · linarith only [pos3,mul_le_mul_of_nonpos_left hx.2 sn]⟩
  have x2 : P.X 2=c := by
    apply (div_eq_iff (P.slab 2 (by constructor <;> norm_num)).ne').mpr
    dsimp [P,den,k,s]; field_simp [sub_ne_zero.mpr cd.ne'] <;> ring
  have x3 : P.X 3=d := by
    apply (div_eq_iff (P.slab 3 (by constructor <;> norm_num)).ne').mpr
    dsimp [P,den,k,s]; field_simp [sub_ne_zero.mpr cd.ne'] <;> ring
  have den2 := P.slab 2 (by constructor <;> norm_num)
  have kb : 0<k-s*b := by
    have cEq := (div_eq_iff den2.ne').mp x2
    change k*2=c*(1+s*2) at cEq
    rcases le_total 0 s with sp | sn
    · nlinarith only [cEq,c0,mul_nonneg sp (sub_nonneg.mpr bc.le)]
    · nlinarith only [k0,mul_nonpos_of_nonpos_of_nonneg sn b0.le]
  let u := b/(k-s*b)
  have u0 : 0<u := div_pos b0 kb
  have u2 : u<2 := by
    apply (div_lt_iff₀ kb).mpr
    have cEq := (div_eq_iff den2.ne').mp x2
    change k*2=c*(1+s*2) at cEq
    change 0<1+s*2 at den2
    nlinarith only [cEq,mul_pos (sub_pos.mpr bc) den2]
  refine ⟨P,u,⟨u0,u2⟩,?_,x2,x3⟩
  apply (div_eq_iff (P.slab u ⟨u0.le,by linarith⟩).ne').mpr
  change k*u=b*(1+s*u)
  dsimp [u]; field_simp [kb.ne'] <;> ring
  all_goals field_simp [show k-b*s ≠ 0 by simpa [mul_comm] using! kb.ne'] <;> ring

def sampleL {K : AnalyticKnot} (P : RailPlacement) (p : ℝ) (x y : ℝ)
    {τ : ℝ} (G : LateralHit K τ (P.X x) (P.X p)) : MarkSample K :=
  .lateral G (P.Y x y)

def sampleA {K : AnalyticKnot} (P : RailPlacement) (p z : ℝ)
    {τ : ℝ} (G : ApexHit K τ (P.X p)) : MarkSample K :=
  .apex G (P.Z p z)

theorem pointL {K : AnalyticKnot} (P : RailPlacement) {p x : ℝ} (y : ℝ)
    (hp : p∈Icc (0:ℝ) 3) (hx : x∈Icc (0:ℝ) 3) (different : p ≠ x)
    {τ : ℝ} (G : LateralHit K τ (P.X x) (P.X p)) :
    (P.sampleL p x y G).point=P.map p (x,y,y^2/(p-x)) :=
  (perspective_rail P.positive.ne' (P.slab p hp).ne' (P.slab x hx).ne' different y).symm

theorem pointA {K : AnalyticKnot} (P : RailPlacement) {p : ℝ} (z : ℝ)
    (hp : p∈Icc (0:ℝ) 3) {τ : ℝ} (G : ApexHit K τ (P.X p)) :
    (P.sampleA p z G).point=P.map p (p,0,z) := by
  dsimp [sampleA,MarkSample.point,X,Z,map,perspective,den]
  have h := (P.slab p hp).ne'
  simp only [zero_div]; congr 2
  field_simp [P.positive.ne',h] <;> ring

end RailPlacement
end
end Trefoil.Cone
