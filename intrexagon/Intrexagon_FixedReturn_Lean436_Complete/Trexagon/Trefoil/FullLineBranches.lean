import TrexagonCompat
import Trefoil.RegularRootBranches
import Trefoil.TangentRulingBranch
import Trefoil.StationaryRulingVertex

namespace Trefoil.OneHole.Extraction
open Set Filter Metric AnalyticRoot
open scoped Topology
noncomputable section

private noncomputable def delta (K : AnalyticKnot) (j : Fin 3) (a b : ℝ) := K.curve b j-K.curve a j

private noncomputable def fraction (K : AnalyticKnot) (j : Fin 3) (a t u : ℝ) :=
  delta K j a u / delta K j a t

private noncomputable def incidence (K : AnalyticKnot) (k : Fin 3) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ∑ j : Fin 3, (delta K j p.1.1 p.2 * delta K k p.1.1 p.1.2 -
    delta K k p.1.1 p.2 * delta K j p.1.1 p.1.2)^2

private theorem analytic_incidence (K : AnalyticKnot) (k : Fin 3) (p : (ℝ × ℝ) × ℝ) :
    AnalyticAt ℝ (incidence K k) p := by
  have side (j : Fin 3) : AnalyticAt ℝ (fun q : (ℝ × ℝ) × ℝ => delta K j q.1.1 q.2) p :=
    ((K.coordAt j _).comp analyticAt_snd).sub ((K.coordAt j _).comp (analyticAt_fst.comp analyticAt_fst))
  have base (j : Fin 3) : AnalyticAt ℝ (fun q : (ℝ × ℝ) × ℝ => delta K j q.1.1 q.1.2) p :=
    ((K.coordAt j _).comp (analyticAt_snd.comp analyticAt_fst)).sub ((K.coordAt j _).comp (analyticAt_fst.comp analyticAt_fst))
  unfold incidence
  simp only [Fin.sum_univ_three]
  exact ((((side 0).mul (base k)).sub ((side k).mul (base 0))).pow 2).add
    ((((side 1).mul (base k)).sub ((side k).mul (base 1))).pow 2) |>.add
    ((((side 2).mul (base k)).sub ((side k).mul (base 2))).pow 2)

private theorem incidence_iff (K : AnalyticKnot) {k : Fin 3} {a t u : ℝ} (den : delta K k a t≠0) :
    incidence K k ((a,t),u)=0 ↔ K.curve u=edge (K.curve a) (K.curve t) (fraction K k a t u) := by
  have coords : incidence K k ((a,t),u)=0 ↔ ∀ j, delta K j a u * delta K k a t = delta K k a u * delta K j a t := by
    unfold incidence
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sub_eq_zero]
  rw [coords]
  constructor
  · intro h
    ext j
    change K.curve u j=(1-delta K k a u/delta K k a t)*K.curve a j+delta K k a u/delta K k a t*K.curve t j
    field_simp [den]
    have e := h j
    unfold delta at e ⊢
    linarith only [e]
  · intro h j
    have eq := congrArg (fun v : Space => v j) h
    change K.curve u j=(1-delta K k a u/delta K k a t)*K.curve a j+delta K k a u/delta K k a t*K.curve t j at eq
    field_simp [den] at eq
    unfold delta at eq ⊢
    linarith only [eq]

private theorem fraction_eq (K : AnalyticKnot) {k : Fin 3} {a t u z : ℝ} (den : delta K k a t≠0)
    (hit : K.curve u=edge (K.curve a) (K.curve t) z) : fraction K k a t u=z := by
  apply (div_eq_iff den).mpr
  have eq := congrArg (fun v : Space => v k) hit
  change K.curve u k=(1-z)*K.curve a k+z*K.curve t k at eq
  dsimp [delta]
  linarith only [eq]

private theorem nonflat_at_hit (K : AnalyticKnot) {k : Fin 3} {a t : ℝ} (den : delta K k a t≠0) (u : ℝ) :
    ¬∀ᶠ v in 𝓝 u, incidence K k ((a,t),v)=0 := by
  intro all
  let hits := supportingLineHits K a t (u-1) (u+1)
  have inside : ∀ᶠ v in 𝓝 u, v∈hits := by
    filter_upwards [all,Ioo_mem_nhds (sub_lt_self u one_pos) (lt_add_of_pos_right u one_pos)] with v zero bound
    exact ⟨Ioo_subset_Icc_self bound,_,(incidence_iff K den).mp zero⟩
  exact (mem_closure_iff_frequently.mp ((finite_supportingLineHits K a t (u-1) (u+1)).countable.dense_compl ℝ u)) (inside.mono (fun _ h n => n h))

private theorem endpoint_graphs (K : AnalyticKnot) :
    ∃ endpoints : Set (Graph ℝ), endpoints.Countable ∧
      ∀ a t : ℝ, K.curve t≠K.curve a → t∈Ioo a (a+1) → contact K a t →
        {v ∈ Ioo a (a+1) | contact K a v}.Finite →
        ∃ G ∈ endpoints, a ∈ G.domain ∧ G.value a=t := by
  classical
  choose sites count cover using fun k => countable_graphs (incidence K k)
  let reduced (k : Fin 3) (G : Graph (ℝ × ℝ)) (p : ℝ × ℝ) := incidence K k (p,G.value p)
  choose ends ct captures using fun k G => countable_graphs (reduced k G)
  refine ⟨⋃ k, ⋃ G ∈ sites k, ends k G,countable_iUnion (fun k => (count k).biUnion (fun G _ => ct k G)),?_⟩
  rintro a t distinct turn ⟨u,hu,z,hz,hit⟩ finite
  obtain ⟨k,den⟩ : ∃ k, delta K k a t≠0 := by
    by_contra! all
    exact distinct (by ext j; exact sub_eq_zero.mp (all j))
  have fr := fraction_eq K den hit
  have zero := (incidence_iff K den).mpr (fr.symm ▸ hit)
  obtain ⟨G,hG,im,gu⟩ := cover k (a,t) u (analytic_incidence K k _) zero (nonflat_at_hit K den u)
  have ag := G.analytic _ im
  have an : AnalyticAt ℝ (reduced k G) (a,t) :=
    (analytic_incidence K k _).comp (f := fun p : ℝ × ℝ => (p,G.value p)) (analyticAt_id.prod ag)
  have root : reduced k G (a,t)=0 := by simpa only [reduced,gu] using! zero
  have varying : ¬∀ᶠ v in 𝓝 t, reduced k G (a,v)=0 := by
    intro zeros
    let U (v : ℝ) := G.value (a,v)
    have au : AnalyticAt ℝ U t := ag.comp (f := fun v : ℝ => (a,v)) (analyticAt_const.prod analyticAt_id)
    have db : AnalyticAt ℝ (fun v => delta K k a v) t := (K.coordAt k _).sub analyticAt_const
    have ax : AnalyticAt ℝ (fun v => fraction K k a v (U v)) t :=
      (((K.coordAt k _).comp au).sub analyticAt_const).div db den
    have h₀ : a<U t := by simpa only [U,gu] using! hu.1
    have h₁ : U t<t := by simpa only [U,gu] using! hu.2
    have hz' : fraction K k a t (U t) ∈ Ioo (0:ℝ) 1 := by simpa only [U,gu,fr] using! hz
    have nearby : ∀ᶠ v in 𝓝 t, v ∈ {v ∈ Ioo a (a+1) | contact K a v} := by
      filter_upwards [zeros,isOpen_Ioo.mem_nhds turn,continuousAt_const.eventually_lt au.continuousAt h₀,
        au.continuousAt.eventually_lt continuousAt_id h₁,ax.continuousAt (isOpen_Ioo.mem_nhds hz'),
        db.continuousAt.eventually_ne den] with v eq hv left right proper dn
      exact ⟨hv,U v,⟨left,right⟩,_,proper,(incidence_iff K dn).mp eq⟩
    exact (mem_closure_iff_frequently.mp (finite.countable.dense_compl ℝ t)) (nearby.mono (fun _ h n => n h))
  obtain ⟨B,hB,ab,val⟩ := captures k G a t an root varying
  exact ⟨B,mem_iUnion.mpr ⟨k,mem_iUnion₂.mpr ⟨G,hG,hB⟩⟩,ab,val⟩

noncomputable def rulingDet (K : AnalyticKnot) (e : ℝ → ℝ) (s : ℝ) : ℝ :=
  binormalForm (deriv K.curve s) (K.curve (e s)-K.curve s) (deriv e s • deriv K.curve (e s))

private theorem det_analytic (K : AnalyticKnot) {e : ℝ → ℝ} {s : ℝ} (a : AnalyticAt ℝ e s) :
    AnalyticAt ℝ (rulingDet K e) s := by
  let A (i : Fin 3) (x : ℝ) := deriv K.curve x i
  let D (i : Fin 3) (x : ℝ) := delta K i x (e x)
  let V (i : Fin 3) (x : ℝ) := deriv e x * deriv K.curve (e x) i
  have aa (i) : AnalyticAt ℝ (A i) s := ((EuclideanSpace.proj (𝕜:=ℝ) i).analyticAt _).comp (K.analytic s trivial).deriv
  have ad (i) : AnalyticAt ℝ (D i) s := ((K.coordAt i _).comp a).sub (K.coordAt i _)
  have av (i) : AnalyticAt ℝ (V i) s := a.deriv.mul ((((EuclideanSpace.proj (𝕜:=ℝ) i).analyticAt _).comp
    (K.analytic (e s) trivial).deriv).comp a)
  exact (((((aa 1).mul (ad 2)).sub ((aa 2).mul (ad 1))).mul (av 0)).add
    ((((aa 2).mul (ad 0)).sub ((aa 0).mul (ad 2))).mul (av 1))).add
    ((((aa 0).mul (ad 1)).sub ((aa 1).mul (ad 0))).mul (av 2))

private noncomputable def tangentTest (K : AnalyticKnot) (e : ℝ → ℝ) (k : Fin 3) (p : ℝ × ℝ) :=
  ∑ j : Fin 3, (deriv K.curve p.2 j * delta K k p.1 (e p.1) -
    deriv K.curve p.2 k * delta K j p.1 (e p.1))^2

private theorem tangentTest_analytic (K : AnalyticKnot) {e : ℝ → ℝ} {a : ℝ} (ae : AnalyticAt ℝ e a)
    (k : Fin 3) (u : ℝ) : AnalyticAt ℝ (tangentTest K e k) (a,u) := by
  have v (i : Fin 3) : AnalyticAt ℝ (fun p : ℝ × ℝ => deriv K.curve p.2 i) (a,u) := by
    let V : ℝ → Space := deriv K.curve
    have hV : AnalyticAt ℝ V u := (K.analytic u trivial).deriv
    have hv : AnalyticAt ℝ (V ∘ (Prod.snd : ℝ × ℝ → ℝ)) (a,u) :=
      hV.comp (x := (a,u)) (f := (Prod.snd : ℝ × ℝ → ℝ)) analyticAt_snd
    exact ((EuclideanSpace.proj (𝕜:=ℝ) i).analyticAt _).comp hv
  have d (i : Fin 3) : AnalyticAt ℝ (fun p : ℝ × ℝ => delta K i p.1 (e p.1)) (a,u) :=
    (show AnalyticAt ℝ (fun x => delta K i x (e x)) a from ((K.coordAt i _).comp ae).sub (K.coordAt i _)).comp
      (x := (a,u)) (f := (Prod.fst : ℝ × ℝ → ℝ)) analyticAt_fst
  unfold tangentTest
  simp only [Fin.sum_univ_three]
  exact ((((v 0).mul (d k)).sub ((v k).mul (d 0))).pow 2).add
    ((((v 1).mul (d k)).sub ((v k).mul (d 1))).pow 2) |>.add
    ((((v 2).mul (d k)).sub ((v k).mul (d 2))).pow 2)

private theorem tangentTest_iff (K : AnalyticKnot) {e : ℝ → ℝ} {k : Fin 3} {s u : ℝ}
    (den : delta K k s (e s) ≠ 0) : tangentTest K e k (s,u)=0 ↔
      ∃ c : ℝ, deriv K.curve u = c • (K.curve (e s)-K.curve s) := by
  unfold tangentTest
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ,true_implies,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero]
  constructor
  · intro h
    refine ⟨deriv K.curve u k / delta K k s (e s),?_⟩
    ext j
    change deriv K.curve u j = deriv K.curve u k / delta K k s (e s) * delta K j s (e s)
    field_simp [den]
    linear_combination h j
  · rintro ⟨c,h⟩ j
    rw [h]
    change c * delta K j s (e s) * delta K k s (e s) = c * delta K k s (e s) * delta K j s (e s)
    ring

structure FullLineTracking (K : AnalyticKnot) (a t : ℝ) where
  endpoint : ℝ → ℝ
  analytic : AnalyticAt ℝ endpoint a
  atAnchor : endpoint a=t
  speed : deriv endpoint a ≠ 0 ∨ ∀ᶠ s in 𝓝 a, endpoint s=t
  constantRank : rulingDet K endpoint a=0 → ∀ᶠ s in 𝓝 a, rulingDet K endpoint s=0
  branches : ∀ u z, K.curve u=edge (K.curve a) (K.curve t) z →
    ∃ g h : ℝ → ℝ, AnalyticAt ℝ g a ∧ AnalyticAt ℝ h a ∧ g a=u ∧ h a=z ∧
      (deriv g a ≠ 0 ∨ ∀ᶠ s in 𝓝 a, g s=u) ∧
      (∀ᶠ s in 𝓝 a, K.curve (g s)=edge (K.curve s) (K.curve (endpoint s)) (h s)) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (a,u), (∃ w, K.curve p.2=edge (K.curve p.1) (K.curve (endpoint p.1)) w) ↔ p.2=g p.1) ∧
      ((∃ c : ℝ, deriv K.curve u=c • (K.curve t-K.curve a)) →
        ∀ᶠ s in 𝓝 a, ∃ c : ℝ, deriv K.curve (g s)=c • (K.curve (endpoint s)-K.curve s)) ∧
      (vertexDet K (a,u)=0 → ∀ᶠ s in 𝓝 a, vertexDet K (s,g s)=0)

theorem generic_full_line_tracking_test (K : AnalyticKnot) (scalar : (ℝ → ℝ) → ℝ → ℝ)
    (analytic : ∀ (e : ℝ → ℝ) (a : ℝ), AnalyticAt ℝ e a → AnalyticAt ℝ (scalar e) a) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad, ∀ t, K.curve t≠K.curve a →
      t∈Ioo a (a+1) → contact K a t → {v ∈ Ioo a (a+1) | contact K a v}.Finite →
      ∃ R : FullLineTracking K a t, scalar R.endpoint a=0 → ∀ᶠ s in 𝓝 a, scalar R.endpoint s=0 := by
  classical
  obtain ⟨ends,ct,cover⟩ := endpoint_graphs K
  let test (G : Graph ℝ) (k : Fin 3) (p : ℝ × ℝ) := incidence K k ((p.1,G.value p.1),p.2)
  choose omitSet small tracks using fun G k => generic_root_branches (test G k) (fun b => if b then vertexDet K else tangentTest K G.value k)
  let oldSkip (G : Graph ℝ) : Set ℝ := (exceptionalZeros (deriv G.value) ∪ exceptionalZeros (rulingDet K G.value)) ∪ ⋃ k, omitSet G k
  let skip (G : Graph ℝ) := oldSkip G ∪ exceptionalZeros (scalar G.value)
  refine ⟨⋃ G∈ends, skip G,ct.biUnion (fun G _ => (((countable_exceptionalZeros _).union (countable_exceptionalZeros _)).union (countable_iUnion (small G))).union (countable_exceptionalZeros _)),?_⟩
  intro a avoid t distinct turn ctact finite
  obtain ⟨B,hB,mem,bt⟩ := cover a t distinct turn ctact finite
  have allGood : a ∉ skip B := fun h => avoid (mem_iUnion₂.mpr ⟨B,hB,h⟩)
  have good : a ∉ oldSkip B := fun h => allGood (.inl h)
  have ab := B.analytic a mem
  have stable : scalar B.value a=0 → ∀ᶠ s in 𝓝 a, scalar B.value s=0 := by
    intro zero
    exact Classical.byContradiction (fun h => allGood (.inr ⟨analytic B.value a ab,zero,h⟩))
  refine ⟨⟨B.value,ab,bt,bt ▸ regular_speed ab (fun h => good (.inl (.inl h))),?_,?_⟩,stable⟩
  · intro zero
    exact Classical.byContradiction (fun h => good (.inl (.inr ⟨det_analytic K ab,zero,h⟩)))
  intro u z hit
  obtain ⟨k,den⟩ : ∃ k, delta K k a t≠0 := by
    by_contra! all
    exact distinct (by ext j; exact sub_eq_zero.mp (all j))
  have denB : delta K k a (B.value a)≠0 := bt.symm ▸ den
  have fr := fraction_eq K den hit
  have zero := (incidence_iff K den).mpr (fr.symm ▸ hit)
  have an : AnalyticAt ℝ (test B k) (a,u) :=
    (analytic_incidence K k _).comp (f := fun p : ℝ × ℝ => ((p.1,B.value p.1),p.2))
      ((analyticAt_fst.prod (ab.comp analyticAt_fst)).prod analyticAt_snd)
  obtain ⟨g,ag,gu,on,sp,unique,tan⟩ := tracks B k a (fun h => good (.inr (mem_iUnion.mpr ⟨k,h⟩))) u an
    (by simpa only [test,bt] using! zero) (by simpa only [test,bt] using! nonflat_at_hit K den u)
  let h (s : ℝ) := fraction K k s (B.value s) (g s)
  have db : AnalyticAt ℝ (fun s => delta K k s (B.value s)) a := ((K.coordAt k _).comp ab).sub (K.coordAt k _)
  have ah : AnalyticAt ℝ h a := (((K.coordAt k _).comp ag).sub (K.coordAt k _)).div db denB
  have near := db.continuousAt.eventually_ne denB
  refine ⟨g,h,ag,ah,gu,by simpa only [h,bt,gu] using! fr,sp,?_,?_,?_,?_⟩
  · filter_upwards [near,on] with s dn eq
    exact (incidence_iff K dn).mp eq
  · filter_upwards [unique,continuous_fst.continuousAt (x := (a,u)) near] with p uniq dn
    rw [←uniq]
    constructor
    · rintro ⟨w,eq⟩
      exact (incidence_iff K dn).mpr ((fraction_eq K dn eq).symm ▸ eq)
    · exact fun zero => ⟨_,(incidence_iff K dn).mp zero⟩
  · intro parallel
    have base := (tangentTest_iff K denB).mpr (by simpa only [bt] using! parallel)
    filter_upwards [near,tan false (tangentTest_analytic K ab k u) base] with s dn tangency
    exact (tangentTest_iff K dn).mp tangency
  · exact tan true (vertexDet_analytic K _)

theorem generic_full_line_tracking (K : AnalyticKnot) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad, ∀ t, K.curve t≠K.curve a →
      t∈Ioo a (a+1) → contact K a t → {v ∈ Ioo a (a+1) | contact K a v}.Finite →
      Nonempty (FullLineTracking K a t) := by
  obtain ⟨bad,count,supply⟩ := generic_full_line_tracking_test K (fun _ _ => 0) (fun _ _ _ => analyticAt_const)
  refine ⟨bad,count,fun a outside t distinct turn contact finite => ?_⟩
  obtain ⟨R,_⟩ := supply a outside t distinct turn contact finite
  exact ⟨R⟩

theorem FullLineTracking.ordered_window {K : AnalyticKnot} {a t : ℝ}
    (R : FullLineTracking K a t) (distinct : K.curve t≠K.curve a) (lo hi : ℝ) :
    let H := supportingLineHits K a t lo hi
    ∃ g h : H → ℝ → ℝ,
      (∀ j, AnalyticAt ℝ (g j) a ∧ AnalyticAt ℝ (h j) a ∧ g j a=j.val ∧
        (deriv (g j) a≠0 ∨ ∀ᶠ s in 𝓝 a, g j s=j.val)) ∧
      ∀ᶠ s in 𝓝 a,
        (∀ j, K.curve (g j s)=edge (K.curve s) (K.curve (R.endpoint s)) (h j s)) ∧
        (∀ j k, (j.val<k.val → g j s<g k s) ∧ (h j a<h k a → h j s<h k s)) ∧
        ∀ u ∈ Icc lo hi, (∃ w, K.curve u=edge (K.curve s) (K.curve (R.endpoint s)) w) →
          ∃ j, u=g j s := by
  classical
  let H := supportingLineHits K a t lo hi
  letI : Finite H := (finite_supportingLineHits K a t lo hi).to_subtype
  choose z hit using fun j : H => j.property.2
  choose g h ag ah gu hz speeds inc uniq tan vertex using fun j : H => R.branches j (z j) (hit j)
  refine ⟨g,h,fun j => ⟨ag j,ah j,gu j,speeds j⟩,?_⟩
  have order (f : H → ℝ → ℝ) (cf : ∀ j, ContinuousAt (f j) a) (j k : H) :
      ∀ᶠ s in 𝓝 a, f j a<f k a → f j s<f k s := by
    by_cases lt : f j a < f k a
    · exact ((cf j).eventually_lt (cf k) lt).mono (fun _ v _ => v)
    · exact Eventually.of_forall (fun _ v => (lt v).elim)
  have orders := eventually_all.mpr (fun j : H => eventually_all.mpr (fun k : H =>
    (order g (fun j => (ag j).continuousAt) j k).and (order h (fun j => (ah j).continuousAt) j k)))
  refine (eventually_all.mpr inc).and ((orders.mono (fun s o j k =>
    ⟨fun e => (o j k).1 (by simpa only [gu] using! e),(o j k).2⟩)).and ?_)
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  by_cases atU : ∃ w, K.curve u=edge (K.curve a) (K.curve t) w
  · let j : H := ⟨u,hu,atU⟩
    exact (uniq j).mono (fun p pr hit => ⟨j,pr.mp hit⟩)
  obtain ⟨k,den⟩ : ∃ k, delta K k a t≠0 := by
    by_contra! all
    exact distinct (by ext j; exact sub_eq_zero.mp (all j))
  let F (p : ℝ × ℝ) := incidence K k ((p.1,R.endpoint p.1),p.2)
  have z : F (a,u) ≠0 := by
    intro zero
    exact atU ⟨_,(incidence_iff K den).mp (by simpa only [F,R.atAnchor] using! zero)⟩
  have cont : ContinuousAt F (a,u) := (analytic_incidence K k _).continuousAt.comp (f := fun p : ℝ × ℝ =>
    ((p.1,R.endpoint p.1),p.2)) ((continuousAt_fst.prodMk (R.analytic.continuousAt.comp continuousAt_fst)).prodMk continuousAt_snd)
  have db : AnalyticAt ℝ (fun s => delta K k s (R.endpoint s)) a := ((K.coordAt k _).comp R.analytic).sub (K.coordAt k _)
  have near := db.continuousAt.eventually_ne (R.atAnchor.symm ▸ den)
  filter_upwards [cont.eventually_ne z,continuous_fst.continuousAt (x:=(a,u)) near] with p nonzero dn
  rintro ⟨w,e⟩
  exact (nonzero ((incidence_iff K dn).mpr ((fraction_eq K dn e).symm ▸ e))).elim

end
end Trefoil.OneHole.Extraction
