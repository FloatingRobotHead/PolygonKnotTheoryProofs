import TrexagonCompat
import PiercingCoordinates

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set
noncomputable section

structure Shape where
  a : ℝ
  b : ℝ
  u : ℝ
  s : ℝ
  v : ℝ
  ha : 0 < a
  hb : 0 < b
  hu : 0 < u
  hus : u < s
  hv : 0 < v
  inside : s + v < 1

noncomputable def strand (g : Shape) (i : Fin 6) (t : ℝ) : ℝ × ℝ :=
  ![((1-t)*(-g.a)+t*g.u,t*g.v), ((1-t)*g.u+t*g.s,g.v),
    ((1-t)*g.s,(1-t)*g.v-t*g.b), (0,(1-t)*(-g.b)+t),
    (t,1-t), (1-t-t*g.a,0)] i

namespace Shape
noncomputable def cTime (g : Shape) := g.a/(g.a+g.u)
noncomputable def dTime (g : Shape) := g.v/(g.v+g.b)
noncomputable def cY (g : Shape) := g.cTime*g.v
noncomputable def dX (g : Shape) := (1-g.dTime)*g.s
noncomputable def onLR (g : Shape) (y : ℝ) := (y+g.b)/(1+g.b)
noncomputable def onBA (g : Shape) (x : ℝ) := (1-x)/(1+g.a)

end Shape
open Shape

noncomputable def listed (g : Shape) (i j : Fin 6) (t r : ℝ) : Prop :=
  (i=0 ∧ j=3 ∧ t=g.cTime ∧ r=g.onLR g.cY) ∨
  (i=2 ∧ j=5 ∧ t=g.dTime ∧ r=g.onBA g.dX) ∨
  (i=3 ∧ j=5 ∧ t=g.onLR 0 ∧ r=g.onBA 0)

private theorem leftRatio {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    x/(x+y) ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hx (add_pos hx hy), (div_lt_one (add_pos hx hy)).mpr (by linarith)⟩

theorem visit_order (g : Shape) :
    g.cTime∈Ioo (0:ℝ) 1 ∧ g.dTime∈Ioo (0:ℝ) 1 ∧
    0<g.onLR 0 ∧ g.onLR 0<g.onLR g.cY ∧ g.onLR g.cY<1 ∧
    0<g.onBA g.dX ∧ g.onBA g.dX<g.onBA 0 ∧ g.onBA 0<1 := by
  have hc := leftRatio g.ha g.hu
  have hd := leftRatio g.hv g.hb
  change g.cTime∈Ioo (0:ℝ) 1 at hc
  change g.dTime∈Ioo (0:ℝ) 1 at hd
  have sp := g.hu.trans g.hus
  have cy : 0<g.cY := mul_pos hc.1 g.hv
  have dx : 0<g.dX := mul_pos (sub_pos.mpr hd.2) sp
  have cy1 : g.cY<1 := by
    dsimp [cY]; nlinarith [mul_pos (sub_pos.mpr hc.2) g.hv,g.inside]
  have dx1 : g.dX<1 := by dsimp [dX]; nlinarith [mul_pos hd.1 sp,g.inside,g.hv]
  have bp : 0<1+g.b := by linarith [g.hb]
  have ap : 0<1+g.a := by linarith [g.ha]
  refine ⟨hc,hd,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [onLR,onBA]
  · simpa using! div_pos g.hb bp
  · exact (div_lt_div_iff_of_pos_right bp).mpr (by linarith)
  · exact (div_lt_one bp).mpr (by linarith)
  · exact div_pos (sub_pos.mpr dx1) ap
  · exact (div_lt_div_iff_of_pos_right ap).mpr (by linarith)
  · exact (div_lt_one ap).mpr (by linarith [g.ha])

private theorem meetC (g : Shape) (t r : ℝ) :
    strand g 0 t = strand g 3 r ↔ t=g.cTime ∧ r=g.onLR g.cY := by
  change (_,_) = (_,_) ↔ _
  rw [Prod.mk.injEq]
  have a := (add_pos g.ha g.hu).ne'
  have b : 1+g.b≠0 := by linarith [g.hb]
  simp only [cTime,onLR,cY,eq_div_iff a,eq_div_iff b]
  constructor
  · rintro ⟨h,k⟩
    have ht : t*(g.a+g.u)=g.a := by linarith only [h]
    refine ⟨ht,?_⟩
    rw [←(eq_div_iff a).mpr ht]; linarith only [k]
  · rintro ⟨h,k⟩
    rw [←(eq_div_iff a).mpr h] at k
    constructor <;> linarith only [h,k]

private theorem meetD (g : Shape) (t r : ℝ) :
    strand g 2 t = strand g 5 r ↔ t=g.dTime ∧ r=g.onBA g.dX := by
  change (_,_) = (_,_) ↔ _
  rw [Prod.mk.injEq]
  have b := (add_pos g.hv g.hb).ne'
  have a : 1+g.a≠0 := by linarith [g.ha]
  simp only [onBA,dX,dTime,eq_div_iff a,eq_div_iff b]
  constructor
  · rintro ⟨h,k⟩
    have ht : t*(g.v+g.b)=g.v := by linarith only [k]
    refine ⟨ht,?_⟩
    rw [←(eq_div_iff b).mpr ht]; linarith only [h]
  · rintro ⟨h,k⟩
    rw [←(eq_div_iff b).mpr h] at k
    constructor <;> linarith only [h,k]

private theorem meetP (g : Shape) (t r : ℝ) :
    strand g 3 t = strand g 5 r ↔ t=g.onLR 0 ∧ r=g.onBA 0 := by
  change (_,_) = (_,_) ↔ _
  rw [Prod.mk.injEq]
  have b : 1+g.b≠0 := by linarith [g.hb]
  have a : 1+g.a≠0 := by linarith [g.ha]
  simp only [onLR,onBA,eq_div_iff a,eq_div_iff b]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]

private noncomputable def mix (x y t : ℝ) := (1-t)*x+t*y

private theorem mix_lt {x y t c : ℝ} (hx : x<c) (hy : y≤c) (ht : t∈Ico (0:ℝ) 1) :
    mix x y t<c := by
  dsimp [mix]; nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hx),
    mul_nonneg ht.1 (sub_nonneg.mpr hy)]

private theorem mix_pos {x y t : ℝ} (hx : 0<x) (hy : 0≤y) (ht : t∈Ico (0:ℝ) 1) :
    0<mix x y t := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hx) (mul_nonneg ht.1 hy)

theorem crossings_iff (g : Shape) {i j : Fin 6} (ij : i<j) {t r : ℝ}
    (ht : t∈Ico (0:ℝ) 1) (hr : r∈Ico (0:ℝ) 1) :
    strand g i t=strand g j r ↔ listed g i j t r := by
  have sp := g.hu.trans g.hus
  have uv : g.u+g.v<1 := by linarith [g.hus,g.inside]
  let sep (p : ℝ × ℝ) := g.v*p.1-g.u*p.2
  let diagonal (p : ℝ × ℝ) := p.1+p.2
  have sep0 : sep (strand g 0 t)<0 := by
    change g.v*((1-t)*(-g.a)+t*g.u)-g.u*(t*g.v)<0
    nlinarith only [mul_pos (mul_pos (sub_pos.mpr ht.2) g.ha) g.hv]
  have sep2 : 0<sep (strand g 2 r) := by
    convert! mix_pos (mul_pos g.hv (sub_pos.mpr g.hus)) (mul_pos g.hu g.hb).le hr using 1
    change _ = mix _ _ _
    unfold mix; change g.v*((1-r)*g.s)-g.u*((1-r)*g.v-r*g.b)=_; ring
  have sum0 : diagonal (strand g 0 t)<1 := by
    convert! mix_lt (show -g.a<1 by linarith [g.ha]) uv.le ht using 1
    change (1-t)*(-g.a)+t*g.u+t*g.v=mix _ _ _; unfold mix; ring
  have sum1 : diagonal (strand g 1 t)<1 := by
    convert! mix_lt uv g.inside.le ht using 1
    change (1-t)*g.u+t*g.s+g.v=mix _ _ _; unfold mix; ring
  have sum2 : diagonal (strand g 2 t)<1 := by
    convert! mix_lt g.inside (show -g.b≤1 by linarith [g.hb]) ht using 1
    change (1-t)*g.s+((1-t)*g.v-t*g.b)=mix _ _ _; unfold mix; ring
  have sum4 : diagonal (strand g 4 r)=1 := by change r+(1-r)=1; ring
  have x1 : 0<(strand g 1 t).1 := mix_pos g.hu sp.le ht
  have x2 : 0<(strand g 2 t).1 := mul_pos (sub_pos.mpr ht.2) sp
  have x3 : (strand g 3 r).1=0 := rfl
  have y0 : (strand g 0 t).2<g.v := by
    change t*g.v<g.v; nlinarith only [mul_pos (sub_pos.mpr ht.2) g.hv]
  have y1 : (strand g 1 r).2=g.v := rfl
  have n01 := fun (e : strand g 0 t=strand g 1 r) => y0.ne ((congrArg Prod.snd e).trans y1)
  have n02 := fun (e : strand g 0 t=strand g 2 r) => (sep0.trans sep2).ne (congrArg sep e)
  have n04 := fun (e : strand g 0 t=strand g 4 r) => sum0.ne ((congrArg diagonal e).trans sum4)
  have n14 := fun (e : strand g 1 t=strand g 4 r) => sum1.ne ((congrArg diagonal e).trans sum4)
  have n24 := fun (e : strand g 2 t=strand g 4 r) => sum2.ne ((congrArg diagonal e).trans sum4)
  have n13 := fun (e : strand g 1 t=strand g 3 r) => x1.ne' ((congrArg Prod.fst e).trans x3)
  have n23 := fun (e : strand g 2 t=strand g 3 r) => x2.ne' ((congrArg Prod.fst e).trans x3)
  have n05 : strand g 0 t≠strand g 5 r := by
    intro e
    have h : t*g.v=0 := congrArg Prod.snd e
    have z := (mul_eq_zero.mp h).resolve_right g.hv.ne'
    have k : (1-t)*(-g.a)+t*g.u=1-r-r*g.a := congrArg Prod.fst e
    rw [z] at k; nlinarith only [k,mul_pos (sub_pos.mpr hr.2) (show 0<1+g.a by linarith [g.ha])]
  have n12 : strand g 1 t≠strand g 2 r := by
    intro e
    have h : g.v=(1-r)*g.v-r*g.b := congrArg Prod.snd e
    have z := (mul_eq_zero.mp (show r*(g.v+g.b)=0 by linarith only [h])).resolve_right (add_pos g.hv g.hb).ne'
    have k : (1-t)*g.u+t*g.s=(1-r)*g.s := congrArg Prod.fst e
    rw [z] at k; nlinarith only [k,mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr g.hus)]
  have n15 : strand g 1 t≠strand g 5 r := fun e => g.hv.ne' (congrArg Prod.snd e)
  have n34 : strand g 3 t≠strand g 4 r := by
    intro e
    have z : 0=r := congrArg Prod.fst e
    have k : (1-t)*(-g.b)+t=1-r := congrArg Prod.snd e
    rw [←z] at k; nlinarith only [k,mul_pos (sub_pos.mpr ht.2) (show 0<1+g.b by linarith [g.hb])]
  have n45 : strand g 4 t≠strand g 5 r := fun e => (sub_pos.mpr ht.2).ne' (congrArg Prod.snd e)
  have c := meetC g t r
  have d := meetD g t r
  have p := meetP g t r
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ (_ : Fin 6) < _) ij)
  all_goals simp (config := { decide := true }) only [listed, Fin.isValue, Fin.reduceEq, false_and, true_and,
    or_false, false_or, or_self]
  all_goals first | assumption | apply iff_false_intro; assumption

theorem strand_injective (g : Shape) (i : Fin 6) : Function.Injective (strand g i) := by
  intro t r e
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  fin_cases i
  · change t*g.v=r*g.v at y
    exact mul_right_cancel₀ g.hv.ne' y
  · change (1-t)*g.u+t*g.s=(1-r)*g.u+r*g.s at x
    exact mul_right_cancel₀ (sub_pos.mpr g.hus).ne' (show t*(g.s-g.u)=r*(g.s-g.u) by linarith only [x])
  · change (1-t)*g.s=(1-r)*g.s at x
    linarith only [mul_right_cancel₀ (g.hu.trans g.hus).ne' x]
  · change (1-t)*(-g.b)+t=(1-r)*(-g.b)+r at y
    exact mul_right_cancel₀ (show 1+g.b≠0 by linarith [g.hb])
      (show t*(1+g.b)=r*(1+g.b) by linarith only [y])
  · exact x
  · change 1-t-t*g.a=1-r-r*g.a at x
    exact mul_right_cancel₀ (show 1+g.a≠0 by linarith [g.ha])
      (show t*(1+g.a)=r*(1+g.a) by linarith only [x])

noncomputable def height (q h : ℝ) (i : Fin 6) (t : ℝ) : ℝ :=
  ![t,(1-t)-t*q,-((1-t)*q),0,-(t*h),-((1-t)*h)] i

theorem alternating_heights (g : Shape) {q h : ℝ} (_hq : 0<q)
    (hh : h∈Ioo 0 ((1-g.dTime)*q)) :
    height q h 3 (g.onLR g.cY)<height q h 0 g.cTime ∧
    height q h 2 g.dTime<height q h 5 (g.onBA g.dX) ∧
    height q h 5 (g.onBA 0)<height q h 3 (g.onLR 0) := by
  obtain ⟨hc,_,_,_,_,hd,_,hp⟩ := visit_order g
  refine ⟨hc.1,?_,?_⟩
  · change -((1-g.dTime)*q)< -((1-g.onBA g.dX)*h)
    nlinarith only [hh.2,mul_pos hd hh.1]
  · change -((1-g.onBA 0)*h)<0
    exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr hp) hh.1)

abbrev V := Fin 3 → ℝ

private noncomputable def chart (w γ tilt : ℝ) (nw : 1-w≠0) : V ≃ᵃ[ℝ] V :=
  let lin : V ≃ₗ[ℝ] V := {
    toFun := fun p => ![-p 0/(1-w)-p 1-tilt*p 2,p 1+γ*p 2,p 2]
    invFun := fun p => ![-(1-w)*(p 0+p 1-γ*p 2+tilt*p 2),p 1-γ*p 2,p 2]
    map_add' := by intro p r; funext i; fin_cases i <;> simp <;> ring
    map_smul' := by intro k p; funext i; fin_cases i <;> simp <;> ring
    left_inv := by intro p; funext i; fin_cases i <;> simp <;> field_simp [nw] <;> ring
    right_inv := by intro p; funext i; fin_cases i <;> simp <;> field_simp [nw] <;> ring }
  lin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ V ![1,0,0])

theorem tilted_frame_at {A X Y L R B : Space} {v w k α β γ : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hk : k∈Ioo (0:ℝ) 1)
    (ap : 0<α) (bp : 0<β) (gp : 0<γ) (total : α+β+γ=1)
    (T : Space ≃ᵃ[ℝ] V) (tb : T B=0) (ta : T A=![1,0,0]) (tr : T R=![0,1,0])
    (tx : T X=![0,0,1]) (tl : T L=![(1-w)/(1-v),-v/(1-v),0])
    (ty : T Y=![α*(1-w)/k,γ/k,-(1-k)/k]) :
    ∃ (g : Shape) (q : ℝ) (T : Space ≃ᵃ[ℝ] V), 0<q ∧
      T A=![-g.a,0,0] ∧ T X=![g.u,g.v,1] ∧
      T Y=![g.s,g.v,-q] ∧ T L=![0,-g.b,0] ∧
      T R=![0,1,0] ∧ T B=![1,0,0] := by
  let q := (1-k)/k
  have qp : 0<q := div_pos (sub_pos.mpr hk.2) hk.1
  let δ := min β (α/q)/2
  have m := lt_min bp (div_pos ap qp)
  have dp : 0<δ := half_pos m
  have db : δ<β := (half_lt_self m).trans_le (min_le_left ..)
  have da : δ*q<α := (lt_div_iff₀ qp).mp ((half_lt_self m).trans_le (min_le_right ..))
  let g : Shape := ⟨w/(1-w),v/(1-v),β-δ,β+δ*q,γ,div_pos hw.1 (sub_pos.mpr hw.2),
    div_pos hv.1 (sub_pos.mpr hv.2),sub_pos.mpr db,by linarith [mul_pos dp qp],gp,by linarith⟩
  have nw := (sub_pos.mpr hw.2).ne'
  let F := chart w γ (1-β+δ) nw
  have val (p : V) : F p=![1-p 0/(1-w)-p 1-(1-β+δ)*p 2,p 1+γ*p 2,p 2] := by
    funext i; fin_cases i
    · change 1+(-p 0/(1-w)-p 1-(1-β+δ)*p 2)=_; simp; ring
    · change 0+(p 1+γ*p 2)=_; simp
    · change 0+p 2=_; simp
  refine ⟨g,q,T.trans F,qp,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [AffineEquiv.trans_apply,ta,tx,ty,tl,tr,tb,val] <;>
    funext i <;> fin_cases i <;> simp [g,q] <;>
    try field_simp [nw,(sub_pos.mpr hv.2).ne',hk.1.ne']
  all_goals try rw [show α=1-β-γ by linarith only [total]] <;> ring_nf
  all_goals ring

theorem side_source_frame {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (base : LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b])
    (side : SideSix K a l r b P) :
    ∃ x y, a<x ∧ x<y ∧ y<l ∧ ∃ (g : Shape) (q : ℝ) (T : Space ≃ᵃ[ℝ] V), 0<q ∧
      T (K.curve a)=![-g.a,0,0] ∧ T (K.curve x)=![g.u,g.v,1] ∧
      T (K.curve y)=![g.s,g.v,-q] ∧ T (K.curve l)=![0,-g.b,0] ∧
      T (K.curve r)=![0,1,0] ∧ T (K.curve b)=![1,0,0] := by
  obtain ⟨x,y,ax,xy,yl,k,hk,α,β,γ,ap,bp,gp,total,T,tb,ta,tr,tx,tl,ty⟩ :=
    side_piercing_coordinates hv hw pl pa base side
  exact ⟨x,y,ax,xy,yl,tilted_frame_at hv hw hk ap bp gp total T tb ta tr tx tl ty⟩

end
end Trefoil.OneHole.Extraction.SideDiagram
