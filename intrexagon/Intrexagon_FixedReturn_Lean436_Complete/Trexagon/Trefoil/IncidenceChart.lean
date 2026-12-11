import TrexagonCompat
import Trefoil.IncidenceRectangle

namespace Trefoil
open Set Filter Metric
open scoped Topology

structure IncidenceChart (K : AnalyticKnot) where
  I : Set ℝ
  J : Set ℝ
  openI : IsOpen I
  openJ : IsOpen J
  connI : IsPreconnected I
  connJ : IsPreconnected J
  nonemptyI : I.Nonempty
  nonemptyJ : J.Nonempty
  U : ℝ × ℝ → ℝ
  Z : ℝ × ℝ → ℝ
  analyticU : AnalyticOnNhd ℝ U (I ×ˢ J)
  analyticZ : AnalyticOnNhd ℝ Z (I ×ˢ J)
  proper : ∀ a ∈ I, ∀ b ∈ J, Z (a,b) ∈ Ioo 0 1
  domain : Set (ℝ × Space)
  openDomain : IsOpen domain
  inBox : ∀ p ∈ domain, (p.1,p.2 0) ∈ I ×ˢ J
  fits : ∀ p ∈ domain, K.curve (p.2 1)=edge (K.curve p.1) (K.curve (p.2 0)) (p.2 2) →
    K.curve (U (p.1,p.2 0))=edge (K.curve p.1) (K.curve (p.2 0)) (Z (p.1,p.2 0))

theorem incidence_chart_of_distinct (K : AnalyticKnot) {a b u z : ℝ}
    (distinct : K.curve u ≠ K.curve a)
    (hz : z ∈ Ioo (0:ℝ) 1) (E : K.curve u=edge (K.curve a) (K.curve b) z)
    (reg : ¬endpointTangent K a u) : ∃ c : IncidenceChart K, (a,!₂[b,u,z])∈c.domain := by
  classical
  let d (p : ℝ × ℝ) (k : Fin 3) := K.curve p.2 k-K.curve p.1 k
  have Ad (k : Fin 3) (p : ℝ × ℝ) : AnalyticAt ℝ (fun q => d q k) p :=
    ((K.coordAt k p.2).comp analyticAt_snd).sub ((K.coordAt k p.1).comp analyticAt_fst)
  have D (k : Fin 3) : HasDerivAt (fun t => d (a,t) k) (deriv K.curve u k) u := by
    rw [←Cap.coordinate_velocity];exact (K.coordAt k u).differentiableAt.hasDerivAt.sub_const (K.curve a k)
  have scale {h s t c : ℝ} (e : K.curve s=edge (K.curve h) (K.curve t) c) (k : Fin 3) :
      d (h,s) k=c*d (h,t) k := by
    have H := congrArg (fun v : Space => v k) e
    change K.curve s k=(1-c)*K.curve h k+c*K.curve t k at H
    dsimp [d];rw [H];ring
  obtain ⟨i,I⟩ : ∃ i, d (a,u) i≠0 := by
    by_contra! H;exact distinct (by ext k;exact sub_eq_zero.mp (H k))
  have Ib : d (a,b) i≠0 := by intro h;apply I;rw [scale E i,h,mul_zero]
  obtain ⟨j,J⟩ : ∃ j, deriv K.curve u j*d (a,u) i-d (a,u) j*deriv K.curve u i≠0 := by
    by_contra! H
    have nv : deriv K.curve u i≠0 := by
      intro zero;apply K.regular u;ext k
      have eq := H k;rw [zero,mul_zero,sub_zero] at eq;exact (mul_eq_zero.mp eq).resolve_right I
    apply reg
    refine ⟨d (a,u) i/deriv K.curve u i,?_⟩
    ext k;change d (a,u) k=_*deriv K.curve u k;field_simp [nv];linarith [H k]
  let f (p : ℝ × ℝ) := d p j/d p i
  let F (p : ℝ × ℝ) := (p.1,f p)
  have AF (p : ℝ × ℝ) (den : d p i≠0) : AnalyticAt ℝ F p :=
    analyticAt_fst.prod ((Ad j p).div (Ad i p) den)
  let L := fderiv ℝ F (a,u)
  have dF : HasFDerivAt F L (a,u) := (AF _ I).differentiableAt.hasFDerivAt
  have fstL (v : ℝ × ℝ) : (L v).1=v.1 := by
    have eq := dF.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (a,u)))
    exact congrArg (fun l : (ℝ × ℝ) →L[ℝ] ℝ => l v) eq
  have slice : HasDerivAt (fun s : ℝ => (a,s)) (0,1) u := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have vel := (D j).div (D i) I
  have V := (dF.comp_hasDerivAt u slice).unique ((hasDerivAt_const _ a).prodMk vel)
  have nonzero : (L (0,1)).2≠0 := by rw [V];exact div_ne_zero J (pow_ne_zero 2 I)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    have x : v.1=0 := (fstL v).symm.trans (congrArg Prod.fst zero)
    have repr : v=v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp [x]
    have yz := congrArg Prod.snd zero
    rw [repr,map_smul] at yz
    exact Prod.ext x ((mul_eq_zero.mp yz).resolve_right nonzero)
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt F iso.toContinuousLinearMap (a,u) :=
    ((AF _ I).contDiffAt (n := 1)).hasStrictFDerivAt' dF (by norm_num)
  let e := strict.toOpenPartialHomeomorph F
  have eu : (a,u)∈e.source := strict.mem_toOpenPartialHomeomorph_source
  have same {h s t c : ℝ} (H : K.curve s=edge (K.curve h) (K.curve t) c) (cn : c≠0) : F (h,s)=F (h,t) := by
    refine Prod.ext (by rfl) ?_;change d (h,s) j/d (h,s) i=d (h,t) j/d (h,t) i
    rw [scale H j,scale H i,mul_div_mul_left _ _ cn]
  have fb := same E hz.1.ne'
  let U (p : ℝ × ℝ) := (e.symm (F p)).2
  have inv : AnalyticAt ℝ e.symm (F (a,b)) := by rw [←fb];exact e.analyticAt_symm' (i := iso) eu (AF _ I) strict.hasFDerivAt.fderiv
  have au : AnalyticAt ℝ U (a,b) := analyticAt_snd.comp (inv.comp (AF _ Ib))
  have Ub : U (a,b)=u := by dsimp [U];rw [←fb];exact congrArg Prod.snd (e.left_inv eu)
  let Z (p : ℝ × ℝ) := d (p.1,U p) i/d p i
  have az : AnalyticAt ℝ Z (a,b) := ((Ad i _).comp (analyticAt_fst.prod au)).div (Ad i _) Ib
  have Zb : Z (a,b)=z := by dsimp [Z];rw [Ub,scale E i];field_simp
  have prop := az.continuousAt.eventually (isOpen_Ioo.mem_nhds (Zb.symm ▸ hz))
  obtain ⟨I₀,hI,J₀,hJ,inside⟩ := mem_nhds_prod_iff.mp (au.eventually_analyticAt.and (az.eventually_analyticAt.and prop))
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨s,hs,bs⟩ := Metric.mem_nhds_iff.mp hJ
  let Box := ball a r ×ˢ ball b s
  have good (p : ℝ × ℝ) (hp : p ∈ Box) := inside (show p ∈ I₀ ×ˢ J₀ from ⟨br hp.1,bs hp.2⟩)
  let A (p : ℝ × Space) := (p.1,p.2 0)
  let S (p : ℝ × Space) := (p.1,p.2 1)
  let R (p : ℝ × Space) := p.2 2
  have ca : Continuous A := continuous_fst.prodMk ((EuclideanSpace.proj 0).continuous.comp continuous_snd)
  have cs : Continuous S := continuous_fst.prodMk ((EuclideanSpace.proj 1).continuous.comp continuous_snd)
  have cr : Continuous R := (EuclideanSpace.proj 2).continuous.comp continuous_snd
  let O := A ⁻¹' Box ∩ S ⁻¹' e.source ∩ {p | R p≠0} ∩ {p | d (A p) i≠0}
  have cd : Continuous (fun p => d (A p) i) := (continuous_iff_continuousAt.mpr (fun p => (Ad i p).continuousAt)).comp ca
  refine ⟨⟨ball a r,ball b s,isOpen_ball,isOpen_ball,(convex_ball a r).isPreconnected,
    (convex_ball b s).isPreconnected,⟨a,mem_ball_self hr⟩,⟨b,mem_ball_self hs⟩,U,Z,
    fun p h => (good p h).1, fun p h => (good p h).2.1, fun _ h _ k => (good _ ⟨h,k⟩).2.2,O,
    ((((isOpen_ball.prod isOpen_ball).preimage ca).inter (e.open_source.preimage cs)).inter
      (isOpen_ne_fun cr continuous_const)).inter (isOpen_ne_fun cd continuous_const),
    fun _ h => h.1.1.1,?_⟩,⟨⟨⟨⟨mem_ball_self hr,mem_ball_self hs⟩,eu⟩,hz.1.ne'⟩,Ib⟩⟩
  intro p hp hit
  have equality : U (A p)=p.2 1 := by
    dsimp [U,A];rw [←same hit hp.1.2];exact congrArg Prod.snd (e.left_inv hp.1.1.2)
  have frac : Z (A p)=p.2 2 := by
    change d (p.1,U (A p)) i / d (A p) i=_
    rw [equality,scale hit i];exact mul_div_cancel_right₀ _ hp.2
  change K.curve (U (A p))=edge _ _ (Z (A p))
  rw [equality,frac];exact hit

theorem incidence_chart_exists (K : AnalyticKnot) {a b u z : ℝ}
    (ha : a ∈ Ico 0 1) (hb : b ∈ Ioo a (a+1)) (hu : u ∈ Ioo a b)
    (hz : z ∈ Ioo (0:ℝ) 1) (E : K.curve u=edge (K.curve a) (K.curve b) z)
    (reg : ¬endpointTangent K a u) : ∃ c : IncidenceChart K, (a,!₂[b,u,z])∈c.domain :=
  incidence_chart_of_distinct K (Cap.distinct_anchor K ha ⟨hu.1,hu.2.trans hb.2⟩) hz E reg

end Trefoil
