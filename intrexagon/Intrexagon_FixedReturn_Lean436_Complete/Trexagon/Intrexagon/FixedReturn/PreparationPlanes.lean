import Intrexagon.FixedReturn.PreparationReturn
import Intrexagon.FixedReturn.AnchoredGeometry

/-!
# Anchored good cutting planes through one fixed return

A two-functional pencil represents the planes through the fixed return.
Nonplanarity makes its scalar Wronskian nontrivial.  Its critical parameters,
the planes tangent at the two return endpoints, and the anchored trisecant
planes give only countably many forbidden source choices.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

private theorem periodic_velocity (K : AnalyticKnot) : Function.Periodic (deriv K.curve) 1 := by
  intro t
  have d := (K.analytic (t+1) trivial).differentiableAt.hasDerivAt.scomp t
    ((hasDerivAt_id t).add_const 1)
  change HasDerivAt (fun s => K.curve (s+1)) (1 • deriv K.curve (t+1)) t at d
  rw [funext K.periodic,one_smul] at d
  exact d.deriv.symm

/-- Repeated lifts of one original point have the same tangent vector. -/
theorem derivative_eq_of_original_point_eq (K : AnalyticKnot) {s t : ℝ}
    (same : K.curve s=K.curve t) : deriv K.curve s=deriv K.curve t := by
  have curve (u : ℝ) : K.curve (Int.fract u)=K.curve u := by
    simpa only [Int.fract,mul_one] using K.periodic.sub_int_mul_eq (x:=u) ⌊u⌋
  have velocity (u : ℝ) : deriv K.curve (Int.fract u)=deriv K.curve u := by
    simpa only [Int.fract,mul_one] using (periodic_velocity K).sub_int_mul_eq (x:=u) ⌊u⌋
  have fraction : Int.fract s=Int.fract t := K.embedded
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    ((curve s).trans (same.trans (curve t).symm))
  rw [←velocity s,←velocity t,fraction]

theorem ReturnCenter.no_parallel_at_line_hit {K : AnalyticKnot} {a f u z : ℝ}
    (F : ReturnCenter K a f) (hit : K.curve u=edge (K.curve a) (K.curve f) z) :
    ¬∃k:ℝ, deriv K.curve u=k • (K.curve f-K.curve a) := by
  rintro ⟨k,parallel⟩
  have k0 : k≠0 := by
    intro zero
    exact K.regular u (by simpa [zero] using parallel)
  have reverse : K.curve f-K.curve a=k⁻¹ • deriv K.curve u := by
    rw [parallel,smul_smul,inv_mul_cancel₀ k0,one_smul]
  rcases F.line_clear u z hit with atA|atF
  · rw [derivative_eq_of_original_point_eq K atA] at reverse
    exact F.anchor_transverse (k⁻¹) (by rw [←reverse]; abel)
  · rw [derivative_eq_of_original_point_eq K atF] at reverse
    exact F.terminal_transverse ⟨k⁻¹,reverse⟩

private theorem pencil_with_axis {d : Space} (nonzero : d≠0) :
    ∃P Q : Space →L[ℝ] ℝ, P d=0 ∧ Q d=0 ∧ Q≠0 ∧
      (∀c:ℝ, P-c • Q≠0) ∧
      ∀X:Space, P X=0 → Q X=0 → ∃z:ℝ, X=z • d := by
  obtain ⟨i,di⟩ : ∃i:Fin 3, d i≠0 := by
    by_contra! all
    exact nonzero (by ext i; exact all i)
  let j := i+1
  let k := i+2
  have ij : i≠j := by fin_cases i <;> decide
  have ik : i≠k := by fin_cases i <;> decide
  have jk : j≠k := by fin_cases i <;> decide
  let e (s : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) s
  let P := d i • e j-d j • e i
  let Q := d i • e k-d k • e i
  have eval (s v : Fin 3) : e s (EuclideanSpace.single v (1:ℝ)) = if s=v then 1 else 0 := by
    simp [e,PiLp.single_apply]
  refine ⟨P,Q,by change d i*d j-d j*d i=0; ring,
    by change d i*d k-d k*d i=0; ring,?_,?_,?_⟩
  · intro zero
    have eq := congrArg (fun N:Space →L[ℝ] ℝ => N (EuclideanSpace.single k (1:ℝ))) zero
    exact di (by simpa [Q,eval,ik] using eq)
  · intro c zero
    have eq := congrArg (fun N:Space →L[ℝ] ℝ => N (EuclideanSpace.single j (1:ℝ))) zero
    exact di (by simpa [P,Q,eval,ij,jk.symm] using eq)
  · intro X p0 q0
    change d i*X j-d j*X i=0 at p0
    change d i*X k-d k*X i=0 at q0
    refine ⟨X i/d i,?_⟩
    have atI : X i=(X i/d i)*d i := (div_mul_cancel₀ _ di).symm
    have atJ : X j=(X i/d i)*d j := by
      calc
        _ = (d j*X i)/d i := (eq_div_iff di).mpr (by nlinarith [p0])
        _ = _ := by ring
    have atK : X k=(X i/d i)*d k := by
      calc
        _ = (d k*X i)/d i := (eq_div_iff di).mpr (by nlinarith [q0])
        _ = _ := by ring
    ext v
    by_cases vi : v=i
    · subst v; exact atI
    by_cases vj : v=j
    · subst v; exact atJ
    have vk : v=k := by fin_cases i <;> fin_cases v <;> first | rfl | contradiction
    subst v
    exact atK

private theorem countable_scalar_zeros {f : ℝ → ℝ}
    (analytic : AnalyticOnNhd ℝ f univ) (nonzero : ∃s, f s≠0) :
    {s | f s=0}.Countable := by
  let v : Space := !₂[1,0,0]
  have vn : v≠0 := by intro zero; have eq := congrArg (fun x:Space => x 0) zero; norm_num [v] at eq
  obtain ⟨s,hs⟩ := nonzero
  have count : {s∈(univ:Set ℝ) | f s • v=0}.Countable := countable_analytic_zeros
    (f:=fun s => f s • v) (I:=univ)
    (fun s _ => (analytic s trivial).fun_smul analyticAt_const)
    isPreconnected_univ ⟨s,trivial,smul_ne_zero hs vn⟩
  have subset : {s | f s=0} ⊆ {s∈(univ:Set ℝ) | f s • v=0} := by
    intro s hs
    exact ⟨trivial,by rw [hs,zero_smul]⟩
  exact count.mono subset

private theorem countable_plane_sources (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    (N : Space →L[ℝ] ℝ) (nonzero : N≠0) (level : ℝ) :
    {s | N (K.curve s)=level}.Countable := by
  have some : ∃s, N (K.curve s)-level≠0 := by
    by_contra! all
    exact nonplanar ⟨N,nonzero,fun s =>
      (sub_eq_zero.mp (all s)).trans (sub_eq_zero.mp (all 0)).symm⟩
  exact (countable_scalar_zeros
    (fun s _ => ((N.analyticAt _).comp (K.analytic s trivial)).sub analyticAt_const) some).mono
    (fun s hs => by change N (K.curve s)-level=0; rw [hs,sub_self])

private theorem pencil_wronskian_nonzero
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K) (A : Space)
    (P Q : Space →L[ℝ] ℝ) (qn : Q≠0) (pn : ∀c:ℝ, P-c • Q≠0) :
    let f := fun s => P (K.curve s-A)
    let g := fun s => Q (K.curve s-A)
    ∃s, deriv f s*g s-f s*deriv g s≠0 := by
  dsimp only
  let f (s:ℝ) := P (K.curve s-A)
  let g (s:ℝ) := Q (K.curve s-A)
  have analytic (N : Space →L[ℝ] ℝ) (s:ℝ) :
      AnalyticAt ℝ (fun s => N (K.curve s-A)) s :=
    (N.analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)
  have someG : ∃s, g s≠0 := by
    by_contra! all
    exact nonplanar ⟨Q,qn,fun s =>
      (sub_eq_zero.mp (by simpa only [g,map_sub] using all s)).trans
        (sub_eq_zero.mp (by simpa only [g,map_sub] using all 0)).symm⟩
  by_contra! all
  obtain ⟨s,gs⟩ := someG
  let c := f s/g s
  have near := ratio_constant (analytic P) (analytic Q) gs all
  let N := P-c • Q
  have flat : (fun u => N (K.curve u-A)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [near,(analytic Q s).continuousAt.eventually_ne gs] with u eq gu
    change f u-c*g u=0
    exact sub_eq_zero.mpr ((div_eq_iff gu).mp eq)
  have eq := (show AnalyticOnNhd ℝ (fun s => N (K.curve s-A)) univ from
    fun s _ => analytic N s).eq_of_eventuallyEq
      (show AnalyticOnNhd ℝ (fun _:ℝ => (0:ℝ)) univ from fun _ _ => analyticAt_const) flat
  have values (u:ℝ) : N (K.curve u)=N A :=
    sub_eq_zero.mp (by simpa only [map_sub] using congrFun eq u)
  exact nonplanar ⟨N,pn c,fun u => (values u).trans (values 0).symm⟩

private theorem independent_change_base_left {A B C : Space}
    (ind : LinearIndependent ℝ ![A-B,C-B]) : LinearIndependent ℝ ![B-A,C-A] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have zero : (-(k 0+k 1)) • (A-B)+k 1 • (C-B)=0 := by
    calc
      _ = k 0 • (B-A)+k 1 • (C-A) := by module
      _ = 0 := by simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using eq
  have kill := Fintype.linearIndependent_iff.mp ind ![-(k 0+k 1),k 1]
    (by simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using zero)
  have second : k 1=0 := kill 1
  have first : k 0=0 := by simpa [second] using kill 0
  fin_cases i <;> assumption

private theorem independent_change_base_last {A B C : Space}
    (ind : LinearIndependent ℝ ![A-C,B-C]) : LinearIndependent ℝ ![B-A,C-A] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have zero : (-(k 0+k 1)) • (A-C)+k 0 • (B-C)=0 := by
    calc
      _ = k 0 • (B-A)+k 1 • (C-A) := by module
      _ = 0 := by simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using eq
  have kill := Fintype.linearIndependent_iff.mp ind ![-(k 0+k 1),k 0]
    (by simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using zero)
  have first : k 0=0 := kill 1
  have second : k 1=0 := by simpa [first] using kill 0
  fin_cases i <;> assumption

/-- For a fixed generic return, only countably many source points fail to
supply a plane that is transverse everywhere and has no anchored collinear
triple.  No globally good-plane assumption is used. -/
theorem ReturnCenter.countable_bad_cutting_points
    {K : AnalyticKnot} {a b : ℝ} (F : ReturnCenter K a b)
    (nonplanar : ¬LiesInPlane K)
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable) :
    ∃bad:Set ℝ, bad.Countable ∧ ∀c∉bad,
      ∃G:AnchoredGoodCut K a b, G.normal (K.curve c)=G.level := by
  obtain ⟨P,Q,p0,q0,qn,pn,axis⟩ := pencil_with_axis (sub_ne_zero.mpr F.distinct)
  let f (s:ℝ) := P (K.curve s-K.curve a)
  let g (s:ℝ) := Q (K.curve s-K.curve a)
  let W (s:ℝ) := deriv f s*g s-f s*deriv g s
  let ratio (s:ℝ) := f s/g s
  let tangentRatio (s:ℝ) := P (deriv K.curve s)/Q (deriv K.curve s)
  let N (k:ℝ) : Space →L[ℝ] ℝ := P-k • Q
  have analytic (M : Space →L[ℝ] ℝ) (s:ℝ) :
      AnalyticAt ℝ (fun s => M (K.curve s-K.curve a)) s :=
    (M.analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)
  have derivative (M : Space →L[ℝ] ℝ) (s:ℝ) :
      deriv (fun s => M (K.curve s-K.curve a)) s=M (deriv K.curve s) :=
    (M.hasFDerivAt.comp_hasDerivAt s
      ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  have countW : {s | W s=0}.Countable := countable_scalar_zeros
    (fun s _ => ((analytic P s).deriv.mul (analytic Q s)).sub
      ((analytic P s).mul (analytic Q s).deriv))
    (pencil_wronskian_nonzero K nonplanar (K.curve a) P Q qn pn)
  have countG : {s | g s=0}.Countable := by
    have subset : {s | g s=0} ⊆ {s | Q (K.curve s)=Q (K.curve a)} := by
      intro s hs
      apply sub_eq_zero.mp
      change Q (K.curve s-K.curve a)=0 at hs
      simpa only [map_sub] using hs
    exact (countable_plane_sources K nonplanar Q qn (Q (K.curve a))).mono subset
  have countAxis : {s | f s=0 ∧ g s=0}.Countable := countG.mono
    (show {s | f s=0 ∧ g s=0} ⊆ {s | g s=0} from fun _ hs => hs.2)
  let badValues := ratio '' {s | W s=0} ∪ tangentRatio '' {s | f s=0 ∧ g s=0} ∪
    ratio '' (Intrexagon.obstructedSecants K a ∪ Intrexagon.obstructedSecants K b)
  have countValues : badValues.Countable :=
    ((countW.image ratio).union (countAxis.image tangentRatio)).union
        ((anchor_partners.union F.partners).image ratio)
  let bad := {s | g s=0} ∪ ⋃k∈badValues, {s | N k (K.curve s)=N k (K.curve a)}
  have countBad : bad.Countable := countG.union
    (countValues.biUnion (fun k _ => countable_plane_sources K nonplanar (N k) (pn k) _))
  refine ⟨bad,countBad,?_⟩
  intro c outside
  have gc : g c≠0 := fun zero => outside (Or.inl zero)
  let k := ratio c
  have onC : N k (K.curve c)=N k (K.curve a) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    change f c-(f c/g c)*g c=0
    rw [div_mul_cancel₀ _ gc,sub_self]
  have regularValue : k∉badValues := fun member =>
    outside (Or.inr (mem_iUnion₂.mpr ⟨k,member,onC⟩))
  have onAxis : N k (K.curve b)=N k (K.curve a) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    change P (K.curve b-K.curve a)-k*Q (K.curve b-K.curve a)=0
    rw [p0,q0,mul_zero,sub_zero]
  have planeValue (s:ℝ) (onPlane:N k (K.curve s)=N k (K.curve a)) : f s=k*g s := by
    have zero := sub_eq_zero.mpr onPlane
    rw [←map_sub] at zero
    exact sub_eq_zero.mp zero
  have transverse (s:ℝ) (onPlane:N k (K.curve s)=N k (K.curve a)) :
      N k (deriv K.curve s)≠0 := by
    intro tangent
    have value := planeValue s onPlane
    have speed : P (deriv K.curve s)=k*Q (deriv K.curve s) := sub_eq_zero.mp tangent
    by_cases gs : g s=0
    · have fs : f s=0 := by rw [value,gs,mul_zero]
      have qspeed : Q (deriv K.curve s)≠0 := by
        intro zero
        have pspeed : P (deriv K.curve s)=0 := by rw [speed,zero,mul_zero]
        obtain ⟨z,line⟩ := axis (K.curve s-K.curve a) fs gs
        have hit : K.curve s=edge (K.curve a) (K.curve b) z := by
          calc
            _ = K.curve a+(K.curve s-K.curve a) := by abel
            _ = K.curve a+z • (K.curve b-K.curve a) := by rw [line]
            _ = _ := by unfold edge; module
        exact F.no_parallel_at_line_hit hit (axis (deriv K.curve s) pspeed zero)
      apply regularValue
      exact Or.inl (Or.inr ⟨s,⟨fs,gs⟩,(div_eq_iff qspeed).mpr speed⟩)
    · have critical : W s=0 := by
        dsimp only [W,f,g]
        rw [derivative P,derivative Q]
        change P (deriv K.curve s)*g s-f s*Q (deriv K.curve s)=0
        rw [value,speed]
        ring
      apply regularValue
      exact Or.inl (Or.inl ⟨s,critical,(div_eq_iff gs).mpr value⟩)
  have anchoredIndependent (s:ℝ) (anchored:s=a ∨ s=b) (x y:ℝ)
      (_onX:N k (K.curve x)=N k (K.curve a))
      (onY:N k (K.curve y)=N k (K.curve a))
      (xs:K.curve x≠K.curve s) (ys:K.curve y≠K.curve s) (yx:K.curve y≠K.curve x) :
      LinearIndependent ℝ ![K.curve x-K.curve s,K.curve y-K.curve s] := by
    apply linearIndependent_fin2.mpr
    refine ⟨sub_ne_zero.mpr ys,?_⟩
    intro z equation
    change z • (K.curve y-K.curve s)=K.curve x-K.curve s at equation
    have hit : K.curve x=edge (K.curve s) (K.curve y) z := by
      calc
        _ = K.curve s+(K.curve x-K.curve s) := by abel
        _ = K.curve s+z • (K.curve y-K.curve s) := by rw [equation]
        _ = _ := by unfold edge; module
    have z0 : z≠0 := by intro zero; exact xs (by simpa [zero,edge] using hit)
    have z1 : z≠1 := by intro one; exact yx (by simpa [one,edge] using hit.symm)
    have blocked : y∈Intrexagon.obstructedSecants K a ∪ Intrexagon.obstructedSecants K b := by
      rcases anchored with rfl|rfl
      · exact Or.inl ⟨x,z,z0,z1,hit,xs⟩
      · exact Or.inr ⟨x,z,z0,z1,hit,xs⟩
    have gy : g y=0 := by
      by_contra gy
      exact regularValue (Or.inr ⟨y,blocked,(div_eq_iff gy).mpr (planeValue y onY)⟩)
    have fy : f y=0 := by rw [planeValue y onY,gy,mul_zero]
    obtain ⟨v,line⟩ := axis (K.curve y-K.curve a) fy gy
    have yLine : K.curve y=edge (K.curve a) (K.curve b) v := by
      calc
        _ = K.curve a+(K.curve y-K.curve a) := by abel
        _ = K.curve a+v • (K.curve b-K.curve a) := by rw [line]
        _ = _ := by unfold edge; module
    rcases anchored with atStart|atEnd
    · subst s
      rcases F.line_clear y v yLine with atA|atB
      · exact ys atA
      · rw [atB] at hit
        rcases F.line_clear x z hit with atA|atB'
        · exact xs atA
        · exact yx (atB.trans atB'.symm)
    · subst s
      rcases F.line_clear y v yLine with atA|atB
      · rw [atA] at hit
        have reversed : K.curve x=edge (K.curve a) (K.curve b) (1-z) := by
          rw [hit]
          unfold edge
          module
        rcases F.line_clear x (1-z) reversed with atA'|atB
        · exact yx (atA.trans atA'.symm)
        · exact xs atB
      · exact ys atB
  refine ⟨⟨N k,N k (K.curve a),rfl,onAxis,transverse,?_⟩,onC⟩
  intro x y z anchored hx hy hz yx zx zy
  rcases anchored with h|h|h|h|h|h
  · subst x
    exact anchoredIndependent a (Or.inl rfl) y z hy hz yx zx zy
  · subst x
    exact anchoredIndependent b (Or.inr rfl) y z hy hz yx zx zy
  · subst y
    apply independent_change_base_left
    exact anchoredIndependent a (Or.inl rfl) x z hx hz yx.symm zy zx
  · subst y
    apply independent_change_base_left
    exact anchoredIndependent b (Or.inr rfl) x z hx hz yx.symm zy zx
  · subst z
    apply independent_change_base_last
    exact anchoredIndependent a (Or.inl rfl) x y hx hy zx.symm zy.symm yx
  · subst z
    apply independent_change_base_last
    exact anchoredIndependent b (Or.inr rfl) x y hx hy zx.symm zy.symm yx

/-- Good cutting points are dense after both endpoints of the return have
already been fixed. -/
theorem ReturnCenter.dense_anchored_good_cuts
    {K : AnalyticKnot} {a b : ℝ} (F : ReturnCenter K a b)
    (nonplanar : ¬LiesInPlane K)
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable) :
    Dense {c | ∃G:AnchoredGoodCut K a b, G.normal (K.curve c)=G.level} := by
  obtain ⟨bad,count,good⟩ := F.countable_bad_cutting_points nonplanar anchor_partners
  exact (count.dense_compl ℝ).mono (fun c hc => good c hc)

/-- Each prescribed original interval may be sampled independently while
the same return AF stays fixed. -/
theorem ReturnCenter.choose_cutting_points
    {K : AnalyticKnot} {a b : ℝ} (F : ReturnCenter K a b)
    (nonplanar : ¬LiesInPlane K)
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable)
    {ι:Type*} (left right:ι→ℝ) (ordered:∀i,left i<right i) :
    ∃(c:ι→ℝ) (G:ι→AnchoredGoodCut K a b),
      (∀i,c i∈Ioo (left i) (right i)) ∧ ∀i,(G i).normal (K.curve (c i))=(G i).level := by
  have each (i:ι) : ∃c∈Ioo (left i) (right i),
      ∃G:AnchoredGoodCut K a b, G.normal (K.curve c)=G.level := by
    obtain ⟨c,good,inside⟩ := (F.dense_anchored_good_cuts nonplanar anchor_partners).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr (ordered i))
    exact ⟨c,inside,good⟩
  choose c inside G onPlane using each
  exact ⟨c,G,inside,onPlane⟩

/-- A nonzero private height has only countably many critical original
source parameters on a nonplanar analytic knot. -/
theorem countable_height_critical_sources
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    (height : Space →L[ℝ] ℝ) (nonzero : height≠0) :
    {s | height (deriv K.curve s)=0}.Countable := by
  have analytic (s:ℝ) : AnalyticAt ℝ (fun s => height (K.curve s)) s :=
    (height.analyticAt _).comp (K.analytic s trivial)
  have derivative (s:ℝ) : deriv (fun s => height (K.curve s)) s=height (deriv K.curve s) :=
    (height.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt).deriv
  have some : ∃s, height (deriv K.curve s)≠0 := by
    by_contra! all
    exact nonplanar ⟨height,nonzero,fun s => is_const_of_deriv_eq_zero
      (fun s => (analytic s).differentiableAt) (fun s => (derivative s).trans (all s)) s 0⟩
  exact countable_scalar_zeros
    (fun s _ => (height.analyticAt _).comp (K.analytic s trivial).deriv) some

/-- The independently chosen good cutting points may simultaneously avoid
all critical parameters of their respective private heights. -/
theorem ReturnCenter.choose_cutting_points_with_heights
    {K : AnalyticKnot} {a b : ℝ} (F : ReturnCenter K a b)
    (nonplanar : ¬LiesInPlane K)
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable)
    {ι:Type*} (left right:ι→ℝ) (ordered:∀i,left i<right i)
    (height:ι→Space →L[ℝ] ℝ) (nonzero:∀i,height i≠0) :
    ∃(c:ι→ℝ) (G:ι→AnchoredGoodCut K a b),
      (∀i,c i∈Ioo (left i) (right i)) ∧
      (∀i,(G i).normal (K.curve (c i))=(G i).level) ∧
      ∀i,height i (deriv K.curve (c i))≠0 := by
  obtain ⟨bad,count,good⟩ := F.countable_bad_cutting_points nonplanar anchor_partners
  have each (i:ι) : ∃c∈Ioo (left i) (right i),
      ∃G:AnchoredGoodCut K a b, G.normal (K.curve c)=G.level ∧
        height i (deriv K.curve c)≠0 := by
    let forbidden := bad ∪ {s | height i (deriv K.curve s)=0}
    have small : forbidden.Countable := count.union
      (countable_height_critical_sources K nonplanar (height i) (nonzero i))
    obtain ⟨c,outside,inside⟩ := (small.dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (ordered i))
    obtain ⟨G,onPlane⟩ := good c (fun h => outside (Or.inl h))
    exact ⟨c,inside,G,onPlane,fun zero => outside (Or.inr zero)⟩
  choose c inside G onPlane regular using each
  exact ⟨c,G,inside,onPlane,regular⟩

end
end Trefoil.FixedReturn
