import TrexagonCompat
import Trefoil.AdverseFocusSectorSelection
import Trefoil.Chunk9Assembly

namespace Trefoil.FocusCases
open Set Filter Metric Cone OneHole OneHole.Extraction Tangle
open scoped Topology
noncomputable section
open private along angleY angleZ cont_angleY cont_angleZ ray_recovery affine_edge_image physical_ray_below from
  Trefoil.AdverseFocusSectorSelection
open private sector_cases from Trefoil.MovingFocusFourAttachments

private theorem radial_coefficient {K : AnalyticKnot} {j x p : ℝ} (G : LateralHit K j x p)
    (xp : 0<x) (off : p≠x) :
    ∃ R : ℝ → ℝ, ContinuousAt R j ∧ R j=x/(p-x) ∧
      ∀ᶠ s in 𝓝 j, angleZ (K.curve s)=R s*(angleY (K.curve s))^2 := by
  let R (s : ℝ) := G.height (s-j)*(K.curve s 0)/(G.velocity (s-j))^2
  have shift : Tendsto (fun s : ℝ => s-j) (𝓝 j) (𝓝 0) := by
    simpa using! (continuous_sub_right j).tendsto j
  have cc : ContinuousAt R j := ((G.ht_cont.comp_of_eq (continuous_sub_right j).continuousAt
    (sub_self j)).mul (K.coordAt 0 j).continuousAt).div
      ((G.vel_cont.comp_of_eq (continuous_sub_right j).continuousAt (sub_self j)).pow 2)
      (by simpa using! pow_ne_zero 2 G.transverse)
  refine ⟨R,cc,?_,?_⟩
  · simp only [R,sub_self,G.quadratic,G.level]
    field_simp [G.transverse,sub_ne_zero.mpr off] <;> ring
  filter_upwards [shift.eventually G.germ,shift.eventually (G.vel_cont.eventually_ne G.transverse),
      (K.coordAt 0 j).continuousAt.eventually_ne (G.level ▸ xp.ne')] with s germ vn xn
  simp only [add_sub_cancel] at germ
  simp only [angleZ,angleY,R,germ.1,germ.2]
  field_simp <;> ring

private theorem angular_graph {K : AnalyticKnot} {j x p : ℝ}
    (G : LateralHit K j x p) (xp : 0<x) (off : p≠x) :
    ∃ (time f H : ℝ → ℝ), AnalyticAt ℝ time 0 ∧ time 0=j ∧ AnalyticAt ℝ f 0 ∧
      ContinuousAt H 0 ∧ H 0=x/(p-x) ∧ ∀ᶠ θ in 𝓝 (0:ℝ),
        angleY (K.curve (time θ))=θ ∧ angleZ (K.curve (time θ))=f θ ∧ f θ=H θ*θ^2 := by
  let X (s : ℝ) := K.curve (j+s) 0
  let Y (s : ℝ) := K.curve (j+s) 1
  let Z (s : ℝ) := K.curve (j+s) 2
  have xx : X 0=x := by simpa [X] using! G.level
  have yy : Y 0=0 := by simpa [Y] using! G.germ.self_of_nhds.1
  have xa : AnalyticAt ℝ X 0 := along 0 K
  have ya : AnalyticAt ℝ Y 0 := along 1 K
  have za : AnalyticAt ℝ Z 0 := along 2 K
  have xn : X 0≠0 := xx ▸ xp.ne'
  let slope (s : ℝ) := Y s/X s
  have sa : AnalyticAt ℝ slope 0 := ya.div xa xn
  have sd : deriv slope 0≠0 := by
    have dy : HasDerivAt Y (G.velocity 0) 0 :=
      G.hasDerivAt_transverse.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add j) (add_zero _).symm
        |>.congr_deriv (mul_one _)
    rw [show deriv slope 0=_ from (dy.div xa.differentiableAt.hasDerivAt xn).deriv,yy]
    simpa using! div_ne_zero (mul_ne_zero G.transverse xn) (pow_ne_zero 2 xn)
  obtain ⟨u,au,u0,_,inv,_⟩ := MovingFocus.analytic_radial_local_inverse sa (by simp [slope,yy]) sd
  let time (θ : ℝ) := j+u θ
  have ac : AnalyticAt ℝ time 0 := analyticAt_const.add au
  have t0 : time 0=j := by simp [time,u0]
  obtain ⟨R,rc,rj,good⟩ := radial_coefficient G xp off
  refine ⟨time,fun θ => Z (u θ)/X (u θ),R ∘ time,ac,t0,(za.div xa xn).comp_of_eq au u0,
    rc.comp_of_eq ac.continuousAt t0,by simp [Function.comp_def,t0,rj],?_⟩
  filter_upwards [inv,(ac.continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds t0))).eventually good]
    with θ invθ g
  exact ⟨invθ,rfl,g.trans (by rw [show angleY (K.curve (time θ))=θ from invθ]; rfl)⟩

private theorem short_weight {L R v : ℝ} (lp : 0<L) (rp : 0<R) (hv : v∈Icc 0 1)
    (cub : (1-v)*L^3≤4*v*R^3) : (1-v)*L^2≤4*R^2 := by
  rcases le_total L R with le|le
  · have := pow_le_pow_left₀ lp.le le 2
    nlinarith only [this,mul_nonneg hv.1 (sq_nonneg L),sq_nonneg R]
  · apply le_of_mul_le_mul_right (a:=R) _ rp
    have cmp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) (sq_nonneg L)) (sub_nonneg.mpr le)
    nlinarith only [cmp,cub,mul_nonneg (sub_nonneg.mpr hv.2) (pow_nonneg rp.le 3)]

private theorem edge_limit {ι : Type*} {l : Filter ι} {U V : ι → Space} {W : Space}
    (u : Tendsto U l (𝓝 W)) (v : Tendsto V l (𝓝 W)) (w : ι → ℝ)
    (unit : ∀ n, w n∈Icc 0 1) :
    Tendsto (fun n => edge (U n) (V n) (w n)) l (𝓝 W) := by
  apply Metric.tendsto_nhds.mpr
  intro r rp
  filter_upwards [u.eventually (ball_mem_nhds W rp),v.eventually (ball_mem_nhds W rp)] with n un vn
  exact convex_ball W r un vn (sub_nonneg.mpr (unit n).2) (unit n).1 (by ring)

private theorem coord_edge (A B : Space) (s : ℝ) (j : Fin 3) :
    edge A B s j=(1-s)*A j+s*B j := by simp [edge,PiLp.add_apply,PiLp.smul_apply]

private theorem coord_limit {ι : Type*} {l : Filter ι} {V : ι → Space} {A : Space}
    (h : Tendsto V l (𝓝 A)) (j : Fin 3) :
    Tendsto (fun n => V n j) l (𝓝 (A j)) :=
  ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).continuous.tendsto A).comp h

private theorem terminal_width {K : AnalyticKnot} {a t c : ℝ}
    (D : FocalInteriorGeometry K a t c) {ι : Type*} {l : Filter ι}
    {L R b v w : ι → ℝ} (l0 : Tendsto L l (𝓝 0)) (r0 : Tendsto R l (𝓝 0))
    (bt : Tendsto b l (𝓝 t)) (ln : ∀ n, L n<0) (rp : ∀ n, 0<R n)
    (vf : ∀ n, v n∈Icc 0 1) (wf : ∀ n, 0<w n)
    (cross : ∀ n, edge (K.curve (c+L n)) (K.curve (c+R n)) (v n)=w n • K.curve (b n)) :
    ∃ M>0, ∀ᶠ n in l, |K.curve (b n) 1|≤M*(R n)^2 ∧
      |K.curve (c+R n) 1|≤M*(R n)^2 ∧ K.curve (b n) 2≤0 := by
  let T := -D.apex.vertical 0
  let A := |D.apex.lateral 0|+1
  have tp : 0<T := neg_pos.mpr D.adverse
  have ap : 0<A := lt_add_of_le_of_pos (abs_nonneg _) zero_lt_one
  have coeff : ∀ᶠ h in 𝓝 (0:ℝ), |D.apex.lateral h|<A ∧
      T/2 < -D.apex.vertical h ∧ -D.apex.vertical h<2*T :=
    (D.apex.lat_cont.abs.eventually (Iio_mem_nhds (lt_add_one _))).and
      (D.apex.vert_cont.neg.eventually (Ioo_mem_nhds (half_lt_self tp) (show T<2*T by simpa only [two_mul] using! lt_add_of_pos_right T tp)))
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have lc : Tendsto (fun n => K.curve (c+L n)) l (𝓝 (K.curve c)) :=
    (kc.tendsto c).comp (by simpa using! tendsto_const_nhds.add l0)
  have rc : Tendsto (fun n => K.curve (c+R n)) l (𝓝 (K.curve c)) :=
    (kc.tendsto c).comp (by simpa using! tendsto_const_nhds.add r0)
  let X (n : ι) := edge (K.curve (c+L n)) (K.curve (c+R n)) (v n)
  have xlim := coord_limit (edge_limit lc rc v vf) 0
  have blim := coord_limit ((kc.tendsto t).comp bt) 0
  rw [D.apex.level] at xlim
  rw [D.terminal.level] at blim
  let W := D.apexLevel/(2*(D.endLevel+1))
  have dp := D.apex_inside.1.trans D.apex_inside.2
  have wp : 0<W := by exact div_pos D.apex_inside.1 (by positivity)
  have smallW : W<1 := by
    dsimp [W]; apply (div_lt_one (by positivity)).mpr; linarith [D.apex_inside.2]
  refine ⟨5*A/W,div_pos (by positivity) wp,?_⟩
  have bz := bt.eventually (physical_ray_below D.terminal D.apex_inside.2 dp)
  filter_upwards [l0.eventually (coeff.and D.apex.germ),r0.eventually (coeff.and D.apex.germ),
    xlim.eventually (Ioi_mem_nhds (half_lt_self D.apex_inside.1)),
    blim.eventually (Ioo_mem_nhds dp (lt_add_one _)),bz] with n H J xlo Bx Bz
  have negB : K.curve (b n) 2≤0 := by
    change K.curve (b n) 2/K.curve (b n) 0≤0 at Bz
    exact le_of_not_gt (fun pos => (not_lt_of_ge Bz) (div_pos pos Bx.1))
  have obs (j : Fin 3) : (1-v n)*K.curve (c+L n) j+v n*K.curve (c+R n) j=
      w n*K.curve (b n) j := (coord_edge _ _ _ j).symm.trans (congrArg (fun z : Space => z j) (cross n))
  have wob : W≤w n := by
    have eq : X n 0=w n*K.curve (b n) 0 := congrArg (fun z : Space => z 0) (cross n)
    have bound := mul_lt_mul_of_pos_left Bx.2 (wf n)
    dsimp [W]; apply (div_le_iff₀ (by positivity)).mpr
    change D.apexLevel/2<X n 0 at xlo
    change w n * K.curve (b n) 0 < w n*(D.endLevel+1) at bound
    rw [eq] at xlo
    linarith only [xlo,bound]
  have zn := obs 2
  rw [H.2.2,J.2.2] at zn
  have low := mul_le_mul_of_nonneg_left H.1.2.1.le
    (mul_nonneg (sub_nonneg.mpr (vf n).2) (pow_nonneg (neg_nonneg.mpr (ln n).le) 3))
  have high := mul_le_mul_of_nonneg_left J.1.2.2.le
    (mul_nonneg (vf n).1 (pow_nonneg (rp n).le 3))
  have cub : (1-v n)*(-(L n))^3≤4*v n*(R n)^3 := by
    apply le_of_mul_le_mul_right (a:=T) _ tp
    have neg := mul_nonpos_of_nonneg_of_nonpos (wf n).le negB
    linear_combination 2 * low + 2 * high + 2 * zn + 2 * neg
  have sq := short_weight (neg_pos.mpr (ln n)) (rp n) (vf n) cub
  rw [neg_sq] at sq
  have mag (h : ℝ) (bounds : |D.apex.lateral h|<A)
      (g : K.curve (c+h) 1=h^2*D.apex.lateral h) : |K.curve (c+h) 1|≤A*h^2 := by
    rw [g,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right bounds.le (sq_nonneg _)
  have lo := mag _ H.1.1 H.2.1
  have hi := mag _ J.1.1 J.2.1
  have wy : w n*|K.curve (b n) 1|≤5*A*(R n)^2 := by
    calc
      _=|w n*K.curve (b n) 1| := by rw [abs_mul,abs_of_pos (wf n)]
      _≤(1-v n)*|K.curve (c+L n) 1|+v n*|K.curve (c+R n) 1| := by
        rw [←obs 1]; simpa [abs_mul,abs_of_nonneg (vf n).1,abs_of_nonneg (sub_nonneg.mpr (vf n).2)] using!
          abs_add_le ((1-v n)*K.curve (c+L n) 1) (v n*K.curve (c+R n) 1)
      _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr (vf n).2),
        mul_le_mul_of_nonneg_left hi (vf n).1,mul_le_mul_of_nonneg_left sq ap.le,
        mul_nonneg (sub_nonneg.mpr (vf n).2) (mul_nonneg ap.le (sq_nonneg (R n)))]
  have big : A≤5*A/W := (le_div_iff₀ wp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left smallW.le ap.le,ap.le])
  refine ⟨?_,hi.trans (mul_le_mul_of_nonneg_right big (sq_nonneg _)),negB⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ wp).mpr
  nlinarith only [wy,mul_le_mul_of_nonneg_right wob (abs_nonneg (K.curve (b n) 1))]

private theorem radial_late_triangle {S B Q X : Space} {k q w : ℝ} (hk : k∈Icc 0 1)
    (hq : q∈Icc 0 1) (hw : w∈Ioo 0 1) (cross : X=w • B)
    (onRay : S=k • edge B Q q) (past : max (X 0) (Q 0)<S 0)
    (beyond : max (X 0) (Q 0)<B 0) : S∈sector X B Q := by
  let β := k*q
  let γ := (1-k)/(1-w)
  let α := 1-β-γ
  have gn : 0≤γ := div_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hw.2.le)
  have bn : 0≤β := mul_nonneg hk.1 hq.1
  have sum : γ+α+β=1 := by dsimp [α]; ring
  have gg : γ*(1-w)=1-k := div_mul_cancel₀ _ (sub_pos.mpr hw.2).ne'
  have coeff : γ*w+α=k*(1-q) := by dsimp only [α,β]; linarith only [gg]
  have eq : S=γ • X+α • B+β • Q := by
    rw [onRay,cross,edge,smul_add,smul_smul,smul_smul,smul_smul,←add_smul,coeff]
  let m := max (X 0) (Q 0)
  have an : 0≤α := by
    by_contra! neg
    have obs : S 0=γ*X 0+α*B 0+β*Q 0 := congrArg (fun z : Space => z 0) eq
    have a := mul_le_mul_of_nonpos_left beyond.le neg.le
    have g := mul_le_mul_of_nonneg_left (le_max_left (X 0) (Q 0)) gn
    have b := mul_le_mul_of_nonneg_left (le_max_right (X 0) (Q 0)) bn
    nlinarith only [obs,a,g,b,congrArg (fun z : ℝ => z*m) sum,past]
  rw [sector,corner_sweep]
  refine ⟨α,β,an,bn,by linarith only [sum,gn],?_⟩
  rw [eq,show γ=1-α-β by linarith only [sum]]; module

private theorem section_limits {ι : Type*} {l : Filter ι} {A Q : ι → Space}
    {B P : Space} (b : Tendsto A l (𝓝 B)) (p : Tendsto Q l (𝓝 P)) (k : ℝ) :
    Tendsto (fun n => edge (A n) (Q n) k) l (𝓝 (edge B P k)) :=
  (b.const_smul (1-k)).add (p.const_smul k)

private theorem below_section {Y Z X r B M h x S : ℝ}
    (rp : 0<r) (bp : 0<B) (hp : 0<h) (xp : 0<x) (front : x<X)
    (small : B*M^2*r<h*x)
    (yb : |Y|≤M*r^2) (zb : Z≤ -h*r^3) (obs : -B≤S) :
    Z/X<S*(Y/X)^2 := by
  have pos := xp.trans front
  have sq := pow_le_pow_left₀ (abs_nonneg Y) yb 2
  rw [sq_abs] at sq
  have raw : Z*X< -B*Y^2 := by
    have h₁ := mul_lt_mul_of_pos_right small (pow_pos rp 3)
    have h₂ := mul_le_mul_of_nonneg_left sq bp.le
    have h₃ := mul_le_mul_of_nonneg_right zb pos.le
    have h₄ := mul_le_mul_of_nonneg_right front.le (mul_nonneg hp.le (pow_nonneg rp.le 3))
    nlinarith only [h₁,h₂,h₃,h₄]
  have h₅ := mul_le_mul_of_nonneg_right obs (sq_nonneg Y)
  rw [div_pow,←mul_div_assoc]
  apply (div_lt_div_iff₀ pos (sq_pos_of_pos pos)).mpr
  nlinarith only [mul_lt_mul_of_pos_right (raw.trans_le h₅) pos]

private theorem angle_order {p x d : ℝ} (pp : 0<p) (px : p<x) (xd : x<d) :
    x/(p-x)<d/(p-d) := by
  rw [show p-x= -(x-p) by ring,show p-d= -(d-p) by ring,div_neg,div_neg,neg_lt_neg_iff,
    div_lt_div_iff₀ (sub_pos.mpr (px.trans xd)) (sub_pos.mpr px)]
  nlinarith only [mul_pos pp (sub_pos.mpr xd)]

private theorem later_pierces_along {K : AnalyticKnot} {a t c j x : ℝ}
    (D : FocalInteriorGeometry K a t c) (G : LateralHit K j x D.apexLevel)
    (cj : c<j) (jt : j<t) (px : D.apexLevel<x) (xd : x<D.endLevel)
    {ι : Type*} {l : Filter ι} {L R b v w : ι → ℝ}
    (l0 : Tendsto L l (𝓝 0)) (r0 : Tendsto R l (𝓝 0)) (bt : Tendsto b l (𝓝 t))
    (ln : ∀ n, L n<0) (rp : ∀ n, 0<R n)
    (vf : ∀ n, v n∈Icc 0 1) (wf : ∀ n, w n∈Ioo 0 1)
    (cross : ∀ n, edge (K.curve (c+L n)) (K.curve (c+R n)) (v n)=w n • K.curve (b n)) :
    ∀ᶠ n in l, let Q := K.curve (c+R n)
               let X := edge (K.curve (c+L n)) Q (v n)
               ∃ s∈Ioo (c+R n) (b n), K.curve s∈sector X (K.curve (b n)) Q := by
  let p := D.apexLevel
  let d := D.endLevel
  have pp : 0<p := D.apex_inside.1
  have xp := pp.trans px
  have dp := xp.trans xd
  let frac := (d-x)/(2*(d-p))
  have den : 0<2*(d-p) := mul_pos (by norm_num) (sub_pos.mpr (px.trans xd))
  have lf : frac∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr xd) den,(div_lt_one den).mpr (by linarith only [px,xd])⟩
  let Q (n : ι) := K.curve (c+R n)
  let B (n : ι) := K.curve (b n)
  let X (n : ι) := edge (K.curve (c+L n)) (Q n) (v n)
  let U (n : ι) := edge (B n) (Q n) frac
  let U₀ := edge (K.curve t) (K.curve c) frac
  let m := (x+(x+d)/2)/2
  let mlo := (p+x)/2
  have mx : mlo<x := by dsimp [mlo]; linarith only [px]
  have xm : x<m := by dsimp [m]; linarith only [xd]
  have pm : p<mlo := by dsimp [mlo]; linarith only [px]
  have md : m<d := by dsimp [m]; linarith only [xd]
  have Ux : U₀ 0=(d+x)/2 := by
    change edge _ _ _ 0=_
    rw [coord_edge,D.terminal.level,D.apex.level]
    change (1-frac)*d+frac*p=_
    have eq : frac*(2*(d-p))=d-x := div_mul_cancel₀ _ den.ne'
    linarith only [eq]
  have mu : m<U₀ 0 := by rw [Ux]; dsimp [m]; linarith only [xd]
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have lc : Tendsto (fun n => K.curve (c+L n)) l (𝓝 (K.curve c)) :=
    (kc.tendsto c).comp (by simpa using! tendsto_const_nhds.add l0)
  have rlim : Tendsto (fun n => c+R n) l (𝓝 c) := by simpa using! tendsto_const_nhds.add r0
  have qc : Tendsto Q l (𝓝 (K.curve c)) := (kc.tendsto c).comp rlim
  have b0 : Tendsto B l (𝓝 (K.curve t)) := (kc.tendsto t).comp bt
  have xc : Tendsto X l (𝓝 (K.curve c)) := edge_limit lc qc v vf
  have uc : Tendsto U l (𝓝 U₀) := section_limits b0 qc frac
  obtain ⟨time,f,H,ta,tj,fa,hc,hcoef,sight⟩ := angular_graph G xp px.ne
  obtain ⟨J,jcont,jcoef,tray⟩ := radial_coefficient D.terminal dp (px.trans xd).ne
  let β := |H 0|+1
  have bp : 0<β := lt_add_of_le_of_pos (abs_nonneg _) zero_lt_one
  let gap (V : Space) := angleZ V-f (angleY V)
  let jl := (c+j)/2
  let jr := (j+t)/2
  have jIn : j∈Ioo jl jr := ⟨by dsimp [jl]; linarith only [cj],by dsimp [jr]; linarith only [jt]⟩
  have so : ∀ᶠ θ in 𝓝 (0:ℝ), ContinuousAt f θ ∧ time θ∈Ioo jl jr ∧
      K.curve (time θ) 0∈Ioo mlo m ∧ -β≤H θ ∧
      angleY (K.curve (time θ))=θ ∧ angleZ (K.curve (time θ))=f θ ∧ f θ=H θ*θ^2 := by
    have cx := (K.coordAt 0 j).continuousAt.comp_of_eq ta.continuousAt tj
    have sx : K.curve (time 0) 0=x := tj ▸ G.level
    filter_upwards [sight,fa.eventually_analyticAt,ta.continuousAt.eventually (tj ▸ Ioo_mem_nhds jIn.1 jIn.2),
      cx.eventually (Ioo_mem_nhds (sx ▸ mx) (sx ▸ xm)),hc.eventually
        (Ioi_mem_nhds (show -β<H 0 by dsimp [β]; linarith only [neg_abs_le (H 0)]))]
      with θ g cont tim xx hlow
    exact ⟨cont.continuousAt,tim,xx,hlow.le,g⟩
  let Safe (V : Space) := m<V 0 ∧ ContinuousAt gap V ∧ time (angleY V)∈Ioo jl jr ∧
    K.curve (time (angleY V)) 0∈Ioo mlo m ∧ -β≤H (angleY V) ∧
    angleY (K.curve (time (angleY V)))=angleY V ∧ angleZ (K.curve (time (angleY V)))=f (angleY V) ∧
    f (angleY V)=H (angleY V)*(angleY V)^2
  have safe : ∀ᶠ n in l, ∀ q∈Icc (0:ℝ) 1, Safe (edge (B n) (U n) q) := by
    have allq : ∀ᶠ z : Space × Space in 𝓝 (K.curve t,U₀), ∀ q∈Icc (0:ℝ) 1, Safe (edge z.1 z.2 q) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro q hq
      let V₀ := edge (K.curve t) U₀ q
      have far : m<V₀ 0 := by
        rw [show V₀ 0=_ from coord_edge _ _ _ _,D.terminal.level]
        change m<(1-q)*d+q*U₀ 0
        rcases hq.1.eq_or_lt with z|pos
        · simpa [←z] using! md
        · nlinarith only [mul_pos pos (sub_pos.mpr mu),mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr md.le)]
      have zero : angleY V₀=0 := by simp [angleY,V₀,U₀,coord_edge,lateral_at_rail D.terminal,D.apex.at_rail,toSpace]
      have path : Continuous (fun z : (Space×Space)×ℝ => edge z.1.1 z.1.2 z.2) := by unfold edge; fun_prop
      have vy : Tendsto angleY (𝓝 V₀) (𝓝 0) := by rw [←zero]; exact cont_angleY _ (xp.trans (xm.trans far)).ne'
      apply (path.continuousAt (x := ((K.curve t,U₀),q))).eventually (show ∀ᶠ V in 𝓝 V₀, Safe V from ?_)
      filter_upwards [vy.eventually so,((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.tendsto V₀).eventually
        (Ioi_mem_nhds far)] with V g farV
      have nz := (xp.trans (xm.trans farV)).ne'
      exact ⟨farV,(cont_angleZ _ nz).sub (g.1.comp (cont_angleY _ nz)),g.2⟩
    exact (b0.prodMk_nhds uc).eventually allq
  obtain ⟨M,Mp,width⟩ := terminal_width D l0 r0 bt ln rp vf (fun n => (wf n).1) cross
  let h := frac*(-D.apex.vertical 0/2)
  have hp : 0<h := mul_pos lf.1 (half_pos (neg_pos.mpr D.adverse))
  have jet := r0.eventually (D.apex.vert_cont.eventually (Iio_mem_nhds (show D.apex.vertical 0 < D.apex.vertical 0/2 by linarith only [D.adverse])))
  have small := ((tendsto_const_nhds (x:=β*M^2)).mul r0).eventually
    (Iio_mem_nhds (show β*M^2*0<h*x by simpa using! mul_pos hp xp))
  have tilt : Tendsto (fun n => angleY (B n)) l (𝓝 0) := by
    have z : angleY (K.curve t)=0 := by simp [angleY,lateral_at_rail D.terminal,toSpace]
    rw [←z]; exact (cont_angleY _ (D.terminal.level ▸ dp.ne')).tendsto.comp b0
  have cmp : H 0<J t := by rw [hcoef,jcoef]; exact angle_order pp px xd
  have order := (hc.tendsto.comp tilt).eventually_lt (jcont.tendsto.comp bt) cmp
  have tim := (rlim.eventually (Iio_mem_nhds (show c<jl by dsimp [jl]; linarith only [cj]))).and
    (bt.eventually (Ioi_mem_nhds (show jr<t by dsimp [jr]; linarith only [jt])))
  have focusLow : K.curve c 0<mlo := D.apex.level.trans_lt pm
  have inner := ((coord_limit xc 0).eventually (Iio_mem_nhds focusLow)).and
    ((coord_limit qc 0).eventually (Iio_mem_nhds focusLow))
  filter_upwards [safe,width,jet,small,order,bt.eventually tray,r0.eventually D.apex.germ,tim,inner] with
    n window widthN jetN sm cmpN obs germ times low
  have beginS : Safe (B n) := by simpa [edge] using! window 0 (left_mem_Icc.mpr zero_le_one)
  have endS : Safe (U n) := by simpa [edge] using! window 1 (right_mem_Icc.mpr zero_le_one)
  have start : 0≤gap (B n) := by
    dsimp only [gap]
    rw [show angleZ (B n)=_ from obs,beginS.2.2.2.2.2.2.2]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right cmpN.le (sq_nonneg _))
  have finish : gap (U n)<0 := by
    have yb : |U n 1|≤M*R n^2 := by
      rw [show U n 1=_ from coord_edge _ _ _ _]
      calc
        _≤(1-frac)*|B n 1|+frac*|Q n 1| := by
          simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr lf.2.le),abs_of_pos lf.1] using!
            abs_add_le ((1-frac)*B n 1) (frac*Q n 1)
        _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left widthN.1 (sub_nonneg.mpr lf.2.le),
          mul_le_mul_of_nonneg_left widthN.2.1 lf.1.le]
    have zb : U n 2≤ -h*(R n)^3 := by
      rw [show U n 2=_ from coord_edge _ _ _ _,show Q n 2=_ from germ.2]
      dsimp only [h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lf.2.le) widthN.2.2,
        mul_le_mul_of_nonneg_left jetN.le (mul_nonneg lf.1.le (pow_nonneg (rp n).le 3))]
    apply sub_neg.mpr
    rw [endS.2.2.2.2.2.2.2]
    exact below_section (rp n) bp hp xp (xm.trans endS.1) sm yb zb endS.2.2.2.2.1
  let path (q : ℝ) := edge (B n) (U n) q
  have cp : Continuous path := by unfold path edge; fun_prop
  have cg : ContinuousOn (fun q => gap (path q)) (Icc 0 1) := fun q hq =>
    (((window q hq).2.1).comp cp.continuousAt).continuousWithinAt
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc' zero_le_one cg
    (show 0∈Icc (gap (path 1)) (gap (path 0)) by simpa [path,edge] using! And.intro finish.le start)
  let V := path q
  let s := time (angleY V)
  have g : Safe V := window q hq
  have xx : K.curve s 0∈Ioo mlo m := g.2.2.2.1
  obtain ⟨k,hk,hit⟩ := ray_recovery _ V ((pp.trans pm).trans xx.1) (xx.2.trans g.1)
    g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1.trans (sub_eq_zero.mp eq).symm)
  have edgePt : V=edge (B n) (Q n) (q*frac) := by dsimp [V,path,U,edge]; module
  rw [edgePt] at hit
  have low' : max (X n 0) (Q n 0)<mlo := max_lt low.1 low.2
  refine ⟨s,⟨times.1.trans g.2.2.1.1,g.2.2.1.2.trans times.2⟩,?_⟩
  apply radial_late_triangle (Ioo_subset_Icc_self hk) (w:=w n) (q:=q*frac) _ (wf n) (cross n) hit
    (low'.trans xx.1) (low'.trans (mx.trans (xm.trans beginS.1)))
  exact ⟨mul_nonneg hq.1 lf.1.le,(mul_le_of_le_one_right hq.1 lf.2.le).trans hq.2⟩

private theorem affine_sector_pullback (F : Space ≃ᵃ[ℝ] Space) {Y X A B : Space}
    (inside : F Y∈sector (F X) (F A) (F B)) : Y∈sector X A B := by
  rw [sector,corner_sweep] at inside ⊢
  obtain ⟨u,v,hu,hv,uv,hit⟩ := inside
  refine ⟨u,v,hu,hv,uv,F.injective ?_⟩
  rw [hit,affine_formula F (X+u • (A-X)+v • (B-X)),affine_formula F A,
    affine_formula F B,affine_formula F X]
  simp only [map_add,map_smul,map_sub]; module

theorem FocalInteriorGeometry.later_lateral_obstructs_events
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c j x : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (G : LateralHit (affineKnot K F) j x D.apexLevel)
    (span : t<a+1) (cj : c<j) (jt : j<t) (px : D.apexLevel<x) (xd : x<D.endLevel) :
    ∃ ε>0, ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E →
      ∃ s∈Ioo (E.D.cut C.i).2 E.b, K.curve s∈C.attachmentSectors := by
  by_contra! lacks
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have positive (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have limit : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose E C loc miss using fun n => lacks (ε n) (positive n)
  let left (n : ℕ) := ((E n).D.cut c).1
  let right (n : ℕ) := ((E n).D.cut c).2
  let L (n : ℕ) := left n-c
  let R (n : ℕ) := right n-c
  have anchor (n) : (E n).a=a := (loc n).anchor
  have active (n) := (C n).active_site_eq (loc n)
  have ord (n) := (E n).D.order c (loc n).active.1
  have cutNear {δ : ℝ} (pos : 0<δ) :
      ∀ᶠ n in atTop, dist (left n) c<δ ∧ dist (right n) c<δ := by
    obtain ⟨d,dp,normal⟩ := localized_cut_parameters_near K span pos
    filter_upwards [limit.eventually (Iio_mem_nhds dp)] with n small
    have adapted := (loc n).mono small.le
    have cutBound : ∀ {L' R' : ℝ} (D' : ResolvedSweep K (E n).a L' R'), L'≤t →
        (∀ i,D'.room i⊆ball (K.curve i) d) →
        ∀ i∈D'.sites, ∀ s∈Icc (D'.cut i).1 (D'.cut i).2, dist s i<δ := by
      rw [anchor n]; exact normal
    have inside := cutBound (E n).D adapted.bracket.2.1.le adapted.support c adapted.active.1
    have lr := (ord n).2.1.trans (ord n).2.2.1
    exact ⟨inside _ (left_mem_Icc.mpr lr.le),inside _ (right_mem_Icc.mpr lr.le)⟩
  have ll : Tendsto left atTop (𝓝 c) := Metric.tendsto_nhds.mpr (fun δ hp => (cutNear hp).mono (fun _ h => h.1))
  have rr : Tendsto right atTop (𝓝 c) := Metric.tendsto_nhds.mpr (fun δ hp => (cutNear hp).mono (fun _ h => h.2))
  have l0 : Tendsto L atTop (𝓝 0) := by simpa [L] using! ll.sub (tendsto_const_nhds (x:=c))
  have r0 : Tendsto R atTop (𝓝 0) := by simpa [R] using! rr.sub (tendsto_const_nhds (x:=c))
  have bt : Tendsto (fun n => (E n).b) atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.mpr
    intro δ pos
    filter_upwards [limit.eventually (Iio_mem_nhds pos)] with n small
    have bracket := (loc n).bracket
    have times := (E n).times
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [small,bracket.1,bracket.2.2.2,times.2.1,times.2.2.1,
      times.2.2.2.1,times.2.2.2.2.1]
  let K' := affineKnot K F
  have base : K'.curve a=0 := by rw [lateral_at_rail D.anchor]; ext z; fin_cases z <;> rfl
  have cross (n) : edge (K'.curve (c+L n)) (K'.curve (c+R n)) (C n).v =
      (C n).w • K'.curve (E n).b := by
    have h := congrArg F (C n).crossing
    simp only [affine_edge_image,active n,anchor n] at h
    change edge (K'.curve (left n)) (K'.curve (right n)) (C n).v =
      edge (K'.curve a) (K'.curve (E n).b) (C n).w at h
    simpa only [L,R,add_sub_cancel,base,edge,smul_zero,zero_add] using! h
  have pierce := later_pierces_along D G cj jt px xd l0 r0 bt
    (fun n => sub_neg.mpr (ord n).2.1) (fun n => sub_pos.mpr (ord n).2.2.1)
    (fun n => Ioo_subset_Icc_self (C n).event_crossing_parameters.1)
    (fun n => (C n).event_crossing_parameters.2) cross
  obtain ⟨n,s,hs,hit⟩ := pierce.exists
  simp only [L,R,add_sub_cancel] at hs hit
  let X := edge (K.curve (left n)) (K.curve (right n)) (C n).v
  have orig : K.curve s∈sector X (K.curve (E n).b) (K.curve (right n)) := by
    apply affine_sector_pullback F
    unfold X; rw [affine_edge_image]; exact hit
  have hs' : s∈Ioo ((E n).D.cut (C n).i).2 (E n).b := by rw [active n]; exact hs
  apply miss n s hs'
  have turn := (E n).times.2.2.2.1.trans ((E n).times.2.2.2.2.1.trans (E n).times.2.2.2.2.2)
  have ar : (E n).a<right n := (ord n).1.trans ((ord n).2.1.trans (ord n).2.2.1)
  rcases sector_cases orig with first|second|⟨g,h,lt,inside⟩
  · exact ((curve_distinct_short K hs.2 (by linarith only [ar,hs.1,turn])).symm first).elim
  · exact ((curve_distinct_short K hs.1 (by linarith only [ar,hs.2,turn])) second).elim
  · apply mem_iUnion.mpr
    refine ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,Or.inr ?_⟩⟩⟩
    simpa only [active n] using! inside

theorem FocalInteriorGeometry.no_clear_event_of_second_site
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c j : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c) (span : t<a+1)
    (noHex : ¬HasTrefoilHexagon K) (spectator : j∈physicalSites K a t) (ne : j≠c) :
    ∃ ε>0, ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E → ¬Disjoint C.attachmentSectors C.attachmentExterior := by
  rcases lt_or_gt_of_ne ne with before|afterFocus
  · exact D.no_clear_event_with_earlier_site span noHex spectator before
  obtain ⟨time,v,hv,hit⟩ := spectator
  let x := v*D.endLevel
  have dp := D.apex_inside.1.trans D.apex_inside.2
  have hx : x∈Ioo 0 D.endLevel := ⟨mul_pos hv.1 dp,by dsimp [x]; nlinarith [mul_pos (sub_pos.mpr hv.2) dp]⟩
  have site : (affineKnot K F).curve j=toSpace (x,0,0) := by
    have h := congrArg F hit
    rw [affine_edge_image] at h
    change (affineKnot K F).curve j=edge ((affineKnot K F).curve a) ((affineKnot K F).curve t) v at h
    rw [h,lateral_at_rail D.anchor,lateral_at_rail D.terminal]
    ext n; fin_cases n <;> simp [edge,toSpace,x,PiLp.smul_apply,PiLp.add_apply]
  have upper := D.after_apex span (fun h => noHex ((hasTrefoilHexagon_affine_iff K F).mp h))
    ⟨afterFocus,time.2⟩ hx site
  obtain ⟨G⟩ := D.ordinary j x time hx upper.ne' site
  obtain ⟨ε,ep,bad⟩ := D.later_lateral_obstructs_events G span afterFocus time.2 upper hx.2
  refine ⟨ε,ep,?_⟩
  intro E C loc clear
  obtain ⟨s,hs,inside⟩ := bad E C loc
  exact disjoint_left.mp clear inside (Or.inl (Or.inr ⟨s,Ioo_subset_Icc_self hs,rfl⟩))

theorem FocalInteriorGeometry.obstructed_losses_at_every_scale
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c j : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c) (span : t<a+1)
    (noHex : ¬HasTrefoilHexagon K) (spectator : j∈physicalSites K a t) (ne : j≠c)
    (windows : LossAtAllScales K a t c) (exposed : Exposed K a) :
    ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E ∧ ¬Disjoint C.attachmentSectors C.attachmentExterior ∧
      ∀ C' : MarkedCrossingChart E.toCrossingWindow, ¬Disjoint C'.attachmentSectors C'.attachmentExterior := by
  obtain ⟨δ,dp,blocked⟩ := D.no_clear_event_of_second_site span noHex spectator ne
  intro ρ pos
  obtain ⟨E,loc⟩ := windows (min ρ δ) (lt_min pos dp)
  have anchor : E.a=a := loc.anchor
  obtain ⟨C,_⟩ := exposed_event_straight_caps E (anchor.symm ▸ exposed)
  exact ⟨E,C,loc.mono (min_le_left ..),blocked E C (loc.mono (min_le_right ..)),
    fun C' => blocked E C' (loc.mono (min_le_right ..))⟩

theorem FocalInteriorGeometry.trefoil_of_clear_event_supply
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c j : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c) (span : t<a+1)
    (spectator : j∈physicalSites K a t) (ne : j≠c)
    (supply : ∀ ε>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E ∧ Disjoint C.attachmentSectors C.attachmentExterior) :
    HasTrefoilHexagon K := by
  by_contra noHex
  obtain ⟨ε,pos,blocked⟩ := D.no_clear_event_of_second_site span noHex spectator ne
  obtain ⟨E,C,loc,clear⟩ := supply ε pos
  exact blocked E C loc clear

theorem FocalInteriorGeometry.selected_adverse_focus_has_no_clear_supply
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c) (noHex : ¬HasTrefoilHexagon K)
    (selected : Chunk9.Selected K a t c) (multiple : Chunk9.SiteCondition .movingFocus K a t c) :
    ¬ (∀ ε>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E ∧ Disjoint C.attachmentSectors C.attachmentExterior) := by
  obtain ⟨j,hj,ne⟩ := multiple
  obtain ⟨E,loc⟩ := selected.loss 1 zero_lt_one
  have span := loc.bracket.2.2.1.trans E.times.2.2.2.2.2
  rw [show E.a=a from loc.anchor] at span
  exact fun supply => noHex (D.trefoil_of_clear_event_supply span hj ne supply)

end
end Trefoil.FocusCases
