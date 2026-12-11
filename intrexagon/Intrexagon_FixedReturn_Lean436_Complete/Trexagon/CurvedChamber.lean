import TrexagonCompat
import Trefoil.Polygon
import EmbeddedHexagonMotion

namespace Trefoil.CurvedChamber
open Set Cone
noncomputable section

structure Params where
  r : ℝ
  s : ℝ
  t : ℝ
  l : ℝ
  q : ℝ
  u : ℝ

noncomputable def dE (g : Params) := 1-g.r+g.s+g.t
noncomputable def dL (g : Params) := 1+g.l-g.q+g.u

structure Valid (g : Params) : Prop where
  r : 0 < g.r
  s : 0 < g.s
  t : 0 < g.t
  l : 0 < g.l
  q : 0 < g.q
  u : 0 < g.u
  minors : g.s*g.l < g.r*g.q
  tu : g.u < g.t
  de : 0 < dE g
  dl : 0 < dL g

noncomputable def points (g : Params) : Fin 6 → Point :=
  ![(0,0,0), (g.s/dE g,g.t/dE g,1/dE g), (-g.q/dL g,g.u/dL g,1/dL g),
    (1,0,0), (0,1,0), (0,0,1)]

noncomputable def vertices (g : Params) : Fin 6 → Space := toSpace ∘ points g

private abbrev HomPoint := ℝ × Point
private noncomputable def lift (v : Point) (k : ℝ) : HomPoint := (k, k • v)
private noncomputable def minor3 (a b c : Point) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1) +
    a.2.2*(b.1*c.2.1-b.2.1*c.1)
private noncomputable def minor4 (a b c d : HomPoint) :=
  a.1*minor3 b.2 c.2 d.2-b.1*minor3 a.2 c.2 d.2+
    c.1*minor3 a.2 b.2 d.2-d.1*minor3 a.2 b.2 c.2

private theorem lift_minor (a b c d : Point) (e f g h : ℝ) :
    minor4 (lift a e) (lift b f) (lift c g) (lift d h) =
      (e*f*g*h) * orient a b c d := by
  dsimp [minor4,minor3,lift,orient]
  ring

private noncomputable def weights (g : Params) : Fin 6 → ℝ := ![1,dE g,dL g,1,1,1]
private noncomputable def hom (g : Params) : Fin 6 → HomPoint :=
  ![(1,0,0,0),(dE g,g.s,g.t,1),(dL g,-g.q,g.u,1),(1,1,0,0),(1,0,1,0),(1,0,0,1)]

private theorem lifts (g : Params) (h : Valid g) (i : Fin 6) :
    lift (points g i) (weights g i) = hom g i := by
  have e := h.de.ne'
  have l := h.dl.ne'
  fin_cases i <;> ext <;> dsimp [lift,points,weights,hom] <;> field_simp [e,l] <;> ring

theorem chamber_gp (g : Params) (h : Valid g) : GeneralPosition (points g) := by
  have away (a b c d : Fin 6) (z : minor4 (hom g a) (hom g b) (hom g c) (hom g d) ≠ 0) :
      orient (points g a) (points g b) (points g c) (points g d) ≠ 0 := by
    intro he; apply z
    simpa only [lifts g h,he,mul_zero] using!
      lift_minor (points g a) (points g b) (points g c) (points g d)
        (weights g a) (weights g b) (weights g c) (weights g d)
  have hr := h.r
  have hs := h.s
  have ht := h.t
  have hl := h.l
  have hq := h.q
  have hu := h.u
  have hm := sub_pos.mpr h.minors
  have htu := sub_pos.mpr h.tu
  constructor
  · apply away 0 1 2 3
    change minor4 (1,0,0,0) (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,1,0,0) ≠ 0
    have idn : (minor4 (1,0,0,0) (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,1,0,0)) = g.t - g.u := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.t - g.u := by exact htu
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 1 2 4
    change minor4 (1,0,0,0) (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,0,1,0) ≠ 0
    have idn : -(minor4 (1,0,0,0) (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,0,1,0)) = g.q + g.s := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.q + g.s := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 1 2 5
    change minor4 (1,0,0,0) (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,0,0,1) ≠ 0
    have idn : (minor4 (1,0,0,0) (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,0,0,1)) = g.q * g.t + g.s * g.u := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.q * g.t + g.s * g.u := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 1 3 4
    change minor4 (1,0,0,0) (dE g,g.s,g.t,1) (1,1,0,0) (1,0,1,0) ≠ 0
    have idn : (minor4 (1,0,0,0) (dE g,g.s,g.t,1) (1,1,0,0) (1,0,1,0)) = 1 := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < 1 := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 1 3 5
    change minor4 (1,0,0,0) (dE g,g.s,g.t,1) (1,1,0,0) (1,0,0,1) ≠ 0
    have idn : -(minor4 (1,0,0,0) (dE g,g.s,g.t,1) (1,1,0,0) (1,0,0,1)) = g.t := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.t := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 1 4 5
    change minor4 (1,0,0,0) (dE g,g.s,g.t,1) (1,0,1,0) (1,0,0,1) ≠ 0
    have idn : (minor4 (1,0,0,0) (dE g,g.s,g.t,1) (1,0,1,0) (1,0,0,1)) = g.s := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.s := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 2 3 4
    change minor4 (1,0,0,0) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,1,0) ≠ 0
    have idn : (minor4 (1,0,0,0) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,1,0)) = 1 := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < 1 := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 2 3 5
    change minor4 (1,0,0,0) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,0,1) ≠ 0
    have idn : -(minor4 (1,0,0,0) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,0,1)) = g.u := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.u := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 2 4 5
    change minor4 (1,0,0,0) (dL g,-g.q,g.u,1) (1,0,1,0) (1,0,0,1) ≠ 0
    have idn : -(minor4 (1,0,0,0) (dL g,-g.q,g.u,1) (1,0,1,0) (1,0,0,1)) = g.q := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.q := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 0 3 4 5
    change minor4 (1,0,0,0) (1,1,0,0) (1,0,1,0) (1,0,0,1) ≠ 0
    have idn : (minor4 (1,0,0,0) (1,1,0,0) (1,0,1,0) (1,0,0,1)) = 1 := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < 1 := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 1 2 3 4
    change minor4 (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,1,0) ≠ 0
    have idn : -(minor4 (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,1,0)) = g.l + g.r := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.l + g.r := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 1 2 3 5
    change minor4 (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,0,1) ≠ 0
    have idn : (minor4 (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,0,1)) = g.l * g.t + g.r * g.u := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.l * g.t + g.r * g.u := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 1 2 4 5
    change minor4 (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,0,1,0) (1,0,0,1) ≠ 0
    have idn : (minor4 (dE g,g.s,g.t,1) (dL g,-g.q,g.u,1) (1,0,1,0) (1,0,0,1)) = g.r * g.q - g.s * g.l := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.r * g.q - g.s * g.l := by exact hm
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 1 3 4 5
    change minor4 (dE g,g.s,g.t,1) (1,1,0,0) (1,0,1,0) (1,0,0,1) ≠ 0
    have idn : -(minor4 (dE g,g.s,g.t,1) (1,1,0,0) (1,0,1,0) (1,0,0,1)) = g.r := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.r := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]
  · apply away 2 3 4 5
    change minor4 (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,1,0) (1,0,0,1) ≠ 0
    have idn : (minor4 (dL g,-g.q,g.u,1) (1,1,0,0) (1,0,1,0) (1,0,0,1)) = g.l := by dsimp [minor4,minor3,dE,dL]; ring
    have pos : (0:ℝ) < g.l := by positivity
    intro zero; rw [zero] at idn; linarith only [idn,pos]

noncomputable def interp (x : Time) (a b : ℝ) := (1-(x:ℝ))*a + (x:ℝ)*b
noncomputable def between (x : Time) (a b : Params) : Params :=
  ⟨interp x a.r b.r, interp x a.s b.s, interp x a.t b.t,
   interp x a.l b.l, interp x a.q b.q, interp x a.u b.u⟩

private theorem interp_pos (x : Time) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0 < interp x a b :=
  convex_Ioi (0:ℝ) ha hb (sub_nonneg.mpr x.2.2) x.2.1 (by ring)

private theorem interp_lt_one (x : Time) {a b : ℝ} (ha : a<1) (hb : b<1) :
    interp x a b < 1 :=
  convex_Iio (1:ℝ) ha hb (sub_nonneg.mpr x.2.2) x.2.1 (by ring)

private theorem between_valid {a b : Params} (ha : Valid a) (hb : Valid b) (x : Time)
    (minor : (between x a b).s * (between x a b).l < (between x a b).r * (between x a b).q) :
    Valid (between x a b) := by
  refine ⟨interp_pos x ha.r hb.r, interp_pos x ha.s hb.s, interp_pos x ha.t hb.t,
    interp_pos x ha.l hb.l, interp_pos x ha.q hb.q, interp_pos x ha.u hb.u, minor, ?_, ?_, ?_⟩
  · have z := interp_pos x (sub_pos.mpr ha.tu) (sub_pos.mpr hb.tu)
    dsimp [between,interp] at *
    linarith only [z]
  · have z := interp_pos x ha.de hb.de
    dsimp [between,interp,dE] at *
    linarith only [z]
  · have z := interp_pos x ha.dl hb.dl
    dsimp [between,interp,dL] at *
    linarith only [z]

noncomputable def trace (a : Params) := Set.range (polygonMap (vertices a))

private theorem segment {a b : Params} (ha : Valid a) (hb : Valid b)
    (minor : ∀ x, (between x a b).s * (between x a b).l < (between x a b).r * (between x a b).q) :
    AmbientIsotopic (trace a) (trace b) := by
  have valid := fun x => between_valid ha hb x (minor x)
  have cont : Continuous (fun x => vertices (between x a b)) := by
    apply continuous_pi
    intro i
    have ce : Continuous (fun x : Time => dE (between x a b)) := by dsimp [dE, between, interp]; fun_prop
    have cl : Continuous (fun x : Time => dL (between x a b)) := by dsimp [dL, between, interp]; fun_prop
    have neE (x : Time) := (valid x).de.ne'
    have neL (x : Time) := (valid x).dl.ne'
    fin_cases i <;> apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp <;>
      apply continuous_pi <;> intro j <;> fin_cases j <;>
      dsimp [vertices,points,toSpace,Function.comp, Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
      first | exact continuous_const | apply Continuous.div _ ce neE | apply Continuous.div _ cl neL
    all_goals first | fun_prop | (dsimp only [between,interp]; fun_prop)
  have h := embedded_hexagon_path (fun x => vertices (between x a b)) cont
    (fun x => (chamber_gp _ (valid x)).embedded)
  have h0 : between 0 a b = a := by cases a; simp [between, interp]
  have h1 : between 1 a b = b := by cases b; simp [between, interp]
  simpa only [h0,h1,trace] using! h

noncomputable def base : Params := ⟨1,1/2,2,1/2,1,1⟩

private theorem isotopic_base (g : Params) (h : Valid g) :
    AmbientIsotopic (trace g) (trace base) := by
  let K := 1+g.r+g.s+g.l+g.q
  have kr : g.r < K := by dsimp [K]; linarith [h.s,h.l,h.q]
  have ks : g.s < K := by dsimp [K]; linarith [h.r,h.l,h.q]
  have kl : g.l < K := by dsimp [K]; linarith [h.r,h.s,h.q]
  have kq : g.q < K := by dsimp [K]; linarith [h.r,h.s,h.l]
  have kp : 0<K := h.r.trans kr
  let v : Params := ⟨g.r/K,g.s/K,g.t,g.l/K,g.q/K,g.u⟩
  have smallR := (div_lt_one kp).mpr kr
  have smallS := (div_lt_one kp).mpr ks
  have smallL := (div_lt_one kp).mpr kl
  have smallQ := (div_lt_one kp).mpr kq
  have minorV : v.s*v.l < v.r*v.q := by
    dsimp [v]; rw [div_mul_div_comm,div_mul_div_comm]
    exact (div_lt_div_iff_of_pos_right (mul_pos kp kp)).mpr h.minors
  have hv : Valid v := by
    refine ⟨div_pos h.r kp,div_pos h.s kp,h.t,div_pos h.l kp,div_pos h.q kp,h.u,minorV,h.tu,?_,?_⟩
    · dsimp [v,dE]; linarith [div_pos h.s kp,h.t]
    · dsimp [v,dL]; linarith [div_pos h.l kp,h.u]
  have scale : AmbientIsotopic (trace g) (trace v) := by
    apply segment h hv
    intro x
    let c := interp x 1 (1/K)
    have cp : 0<c := interp_pos x zero_lt_one (one_div_pos.mpr kp)
    have eq (z : ℝ) : interp x z (z/K) = c*z := by dsimp [interp,c]; ring
    change interp x g.s (g.s/K) * interp x g.l (g.l/K) < interp x g.r (g.r/K) * interp x g.q (g.q/K)
    simp only [eq]
    nlinarith only [mul_pos (mul_pos cp cp) (sub_pos.mpr h.minors)]
  let w : Params := {v with r := 1, q := 1}
  have sl : v.s*v.l < 1 := by
    exact (mul_lt_mul_of_pos_left smallL hv.s).trans (by simpa using! smallS)
  have hw : Valid w := by
    exact ⟨zero_lt_one,hv.s,hv.t,hv.l,zero_lt_one,hv.u,by simpa [w] using! sl,
      hv.tu,by dsimp [dE,w]; linarith [hv.s,hv.t],by dsimp [dL,w]; linarith [hv.l,hv.u]⟩
  have grow : AmbientIsotopic (trace v) (trace w) := by
    apply segment hv hw
    intro x
    have incr (z : ℝ) (sz : z<1) : z ≤ interp x z 1 := by
      dsimp [interp]; nlinarith only [mul_nonneg x.2.1 (sub_nonneg.mpr sz.le)]
    have fix (z : ℝ) : interp x z z = z := by dsimp [interp]; ring
    change interp x v.s v.s * interp x v.l v.l < interp x v.r 1 * interp x v.q 1
    rw [fix,fix]
    exact minorV.trans_le (mul_le_mul (incr _ smallR) (incr _ smallQ) hv.q.le
      (hv.r.le.trans (incr _ smallR)))
  have hb : Valid base := by constructor <;> norm_num [base,dE,dL]
  have finish : AmbientIsotopic (trace w) (trace base) := by
    apply segment hw hb
    intro x
    change interp x v.s (1/2) * interp x v.l (1/2) < interp x 1 1 * interp x 1 1
    have eq : interp x 1 1 = 1 := by dsimp [interp]; ring
    rw [eq,one_mul]
    have p := interp_pos x hv.s (by norm_num : 0<(1:ℝ)/2)
    have s := interp_lt_one x smallS (by norm_num : (1:ℝ)/2<1)
    have l := interp_lt_one x smallL (by norm_num : (1:ℝ)/2<1)
    exact (mul_lt_mul_of_pos_left l p).trans (by simpa using! s)
  exact scale.trans (grow.trans finish)

theorem chamber_isotopic {g g' : Params} (hg : Valid g) (hg' : Valid g') :
    AmbientIsotopic (trace g) (trace g') := (isotopic_base g hg).trans (isotopic_base g' hg').symm

end
end Trefoil.CurvedChamber
