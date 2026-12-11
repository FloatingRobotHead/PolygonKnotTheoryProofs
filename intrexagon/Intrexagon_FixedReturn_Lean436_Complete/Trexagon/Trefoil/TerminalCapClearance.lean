import TrexagonCompat
import Trefoil.SingleSiteEndpointFocus

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
open private coordinate_pair from RestoreTransverseSite
open private strip_above from RestoreEndpointSectors

private theorem simple_of_regular {K : AnalyticKnot} {a b : ℝ} (ab : a<b) (span : b<a+1)
    (regular : ¬contact K a b) : simpleClosure K a b := by
  have ne := (curve_distinct_short K ab span).symm
  have inj : Function.Injective (edge (K.curve a) (K.curve b)) :=
    fun x y h => AffineMap.lineMap_injective ℝ ne (by simpa only [AffineMap.lineMap_apply_module,edge] using! h)
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,hk,rfl⟩ ⟨u,hu,hit⟩
  rw [←EndpointBall.revEdge _ _ k] at hit
  have pos : 0<1-k := sub_pos.mpr hk.2
  have small : 1-k<1 := by linarith [hk.1]
  have ulo : a<u := lt_of_le_of_ne hu.1 (by
    rintro rfl
    have q : edge (K.curve a) (K.curve b) 0=edge (K.curve a) (K.curve b) (1-k) := by simpa [edge] using! hit
    exact pos.ne (inj q))
  have uhi : u<b := lt_of_le_of_ne hu.2 (by
    rintro rfl
    have q : edge (K.curve a) (K.curve u) 1=edge (K.curve a) (K.curve u) (1-k) := by simpa [edge] using! hit
    exact small.ne' (inj q))
  exact regular ⟨u,⟨ulo,uhi⟩,1-k,⟨pos,small⟩,hit⟩

theorem terminal_cap_clear_with_frame (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t) {η : ℝ} (hp : 0<η) :
    ∃ f∈Ioo (max i (t-η)) t, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      r<f ∧ f<E.b ∧
      LinearIndependent ℝ ![K.curve r-K.curve E.b,K.curve f-K.curve E.b] ∧
      (∀ u∈Icc r f, dist (K.curve f) (K.curve E.b) ≤ dist (K.curve u) (K.curve E.b)) ∧
      (∃ J : Space ≃ₜ Space, (∀ x∉ball (K.curve t) η, J x=x) ∧
        (∀ u∈Icc E.a f, J (K.curve u)=K.curve u) ∧
        (∀ u∈Icc (0:ℝ) 1, J (edge (K.curve E.b) (K.curve E.a) u)=edge (K.curve E.b) (K.curve E.a) u) ∧
        J '' (K.curve '' Icc f E.b)=edge (K.curve f) (K.curve E.b) '' Icc 0 1) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (r,E.b), simpleClosure K q.1 q.2 →
        ∃ J : Space ≃ₜ Space, (∀ x∉ball (K.curve t) η, J x=x) ∧
          (∀ u∈Icc q.1 f, J (K.curve u)=K.curve u) ∧
          (∀ u∈Icc (0:ℝ) 1, J (edge (K.curve q.2) (K.curve q.1) u)=edge (K.curve q.2) (K.curve q.1) u) ∧
          J '' (K.curve '' Icc f q.2)=edge (K.curve f) (K.curve q.2) '' Icc 0 1) ∧
      ∀ v∈Icc (0:ℝ) 1, ∀ g h : ℝ, h<1 →
        let X := edge (K.curve l) (K.curve r) v
        Disjoint (stripWithSide X (K.curve E.a) (K.curve l) g h ∪
          stripWithSide X (K.curve E.b) (K.curve r) g h)
          (edge (K.curve f) (K.curve E.b) '' Icc 0 1) := by
  have ai := site.1.1
  have it := site.1.2
  have at' := ai.trans it
  obtain ⟨u,ut,trim⟩ := EndpointBall.uniform_trim_at_end K at' span hp
  obtain ⟨v,vt,priv⟩ := EndpointBall.uniform_trim_at_end K it (by linarith) hp
  let m := max (max i (t-η)) (max u v)
  have mt : m<t := max_lt (max_lt it (by linarith)) (max_lt ut vt)
  obtain ⟨f,win,off⟩ := ((Ioo_infinite mt).diff (finite_supportingLineHits K a t a t)).nonempty
  have low := (le_max_left (max i (t-η)) (max u v)).trans_lt win.1
  have uf := ((le_max_left u v).trans (le_max_right (max i (t-η)) (max u v))).trans_lt win.1
  have vf := ((le_max_right u v).trans (le_max_right (max i (t-η)) (max u v))).trans_lt win.1
  have if' := (le_max_left i (t-η)).trans_lt low
  let delta : ℝ → Space := fun s => K.curve s-K.curve t
  have independent : LinearIndependent ℝ ![delta a,delta f] := by
    apply linearIndependent_fin2.mpr
    refine ⟨sub_ne_zero.mpr (curve_distinct_short K win.2 (by linarith)).symm,?_⟩
    intro k eq
    change k • delta f=delta a at eq
    have nz : k≠0 := by
      intro z; subst k; change (0:ℝ) • delta f=delta a at eq; rw [zero_smul] at eq
      exact (curve_distinct_short K at' span).symm (sub_eq_zero.mp eq.symm)
    have eq' : delta f=k⁻¹ • delta a := by rw [←eq,smul_smul,inv_mul_cancel₀ nz,one_smul]
    apply off ⟨⟨(ai.trans if').le,win.2.le⟩,1-k⁻¹,?_⟩
    have spatial : K.curve f=(k⁻¹) • (K.curve a-K.curve t)+K.curve t := sub_eq_iff_eq_add.mp eq'
    rw [spatial]; unfold edge; module
  obtain ⟨M,N,ma,mf,na,nf⟩ := coordinate_pair independent
  let G := M-N
  have ga : G (K.curve t)<G (K.curve a) := by
    rw [←sub_pos,←map_sub]; change 0<M (delta a)-N (delta a); rw [ma,na]; norm_num
  have gf : G (K.curve f)<G (K.curve t) := by
    rw [←sub_neg,←map_sub]; change M (delta f)-N (delta f)<0; rw [mf,nf]; norm_num
  obtain ⟨z,hz,eq⟩ := site.2
  have gi : G (K.curve t)<G (K.curve i) := by
    rw [eq]; simp only [edge,map_add,map_smul,smul_eq_mul]
    nlinarith [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr ga)]
  have c := (K.analytic.contDiff (n:=1)).continuous
  have ge : ∀ᶠ p : Space × ℝ in 𝓝 (K.curve i,t),
      G (K.curve f)<G (K.curve p.2) ∧ G (K.curve p.2)<G p.1 ∧ G (K.curve p.2)<G (K.curve a) := by
    have C := (G.continuous.comp c).comp (continuous_snd (X:=Space))
    exact (continuousAt_const.eventually_lt (C.continuousAt (x:=(K.curve i,t))) gf).and
      (((C.continuousAt (x:=(K.curve i,t))).eventually_lt (G.continuous.comp continuous_fst).continuousAt gi).and
        ((C.continuousAt (x:=(K.curve i,t))).eventually_lt continuousAt_const ga))
  obtain ⟨d,dp,good⟩ := Metric.mem_nhds_iff.mp ge
  have first := trim f ⟨uf,win.2⟩
  let axes (p : ℝ × ℝ) : Fin 2 → Space := ![K.curve p.1-K.curve p.2,K.curve f-K.curve p.2]
  have contAxes : Continuous axes := continuous_pi (fun j => by
    fin_cases j
    · exact (c.comp continuous_fst).sub (c.comp continuous_snd)
    · exact continuous_const.sub (c.comp continuous_snd))
  have atSite : LinearIndependent ℝ (axes (i,t)) := by
    have offset : K.curve i-K.curve t=(1-z) • (K.curve a-K.curve t) := by rw [eq]; unfold edge; module
    apply linearIndependent_fin2.mpr
    refine ⟨(linearIndependent_fin2.mp independent).1,?_⟩
    intro m col
    apply (linearIndependent_fin2.mp independent).2 ((1-z)⁻¹*m)
    change m • (K.curve f-K.curve t)=K.curve i-K.curve t at col
    change ((1-z)⁻¹*m) • (K.curve f-K.curve t)=K.curve a-K.curve t
    rw [mul_smul,col,offset,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hz.2.ne'),one_smul]
  have frameNear := contAxes.continuousAt (x:=(i,t)) atSite.eventually
  have second := priv f ⟨vf,win.2⟩
  obtain ⟨d₁,d₁p,firstNear⟩ := Metric.mem_nhds_iff.mp first
  obtain ⟨d₂,d₂p,both⟩ := Metric.mem_nhds_iff.mp ((second.and second.eventually_nhds).and frameNear)
  obtain ⟨δ,δp,cuts⟩ := localized_cut_parameters_near K span d₂p
  let ε := min (min δ d) (min d₁ d₂)
  refine ⟨f,⟨low,win.2⟩,ε,lt_min (lt_min δp dp) (lt_min d₁p d₂p),?_⟩
  intro E loc
  dsimp only
  have base := loc.anchor
  have bd : dist E.b t<ε := by
    rw [Real.dist_eq,abs_lt]; obtain ⟨_,lp,pb,bq,qr,_⟩ := E.times
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2]
  have δbound : ε≤δ := (min_le_left ..).trans (min_le_left ..)
  have dbound : ε≤d := (min_le_left ..).trans (min_le_right ..)
  have first' := firstNear (show (E.a,E.b)∈ball (a,t) d₁ from
    max_lt (by simpa [base] using! d₁p) (bd.trans_le ((min_le_right ..).trans (min_le_left ..))))
  have nearCut {b L R : ℝ} (eq : b=a) (D : ResolvedSweep K b L R) (lt : L≤t)
      (rooms : ∀ j, D.room j⊆ball (K.curve j) δ) (hi : i∈D.sites) :
      dist (D.cut i).2 i<d₂ := by
    subst b
    exact cuts D lt rooms i hi _ (right_mem_Icc.mpr ((D.order i hi).2.1.trans (D.order i hi).2.2.1).le)
  have close := nearCut base E.D loc.bracket.2.1.le (loc.mono δbound).support loc.active.1
  obtain ⟨⟨privNow,privNear⟩,frameNow⟩ := both
    (show ((E.D.cut i).2,E.b)∈ball (i,t) d₂ from max_lt close (bd.trans_le ((min_le_right ..).trans (min_le_right ..))))
  have ab := E.times.1.trans (E.times.2.1.trans E.times.2.2.1)
  have ba := (E.times.2.2.2.1.trans E.times.2.2.2.2.1).trans E.times.2.2.2.2.2
  have reg : ¬contact K E.a E.b := base ▸ loc.regular.2
  refine ⟨privNow.1,first'.2.1,frameNow,privNow.2.2.1,first'.2.2.2 (simple_of_regular ab ba reg),
    privNear.mono (fun q h => h.2.2.2),?_⟩
  intro v hv g h hm
  have data {x} (inRoom : x∈E.D.room i) := good
    (show (x,E.b)∈ball (K.curve i,t) d from max_lt ((loc.support i inRoom).trans_le dbound) (bd.trans_le dbound))
  have ord := E.D.order i loc.active.1
  have lr := (ord.2.1.trans ord.2.2.1).le
  have firstHit := data (E.D.localArc i loc.active.1 ⟨_,left_mem_Icc.mpr lr,rfl⟩)
  have lastHit := data (E.D.localArc i loc.active.1 ⟨_,right_mem_Icc.mpr lr,rfl⟩)
  have middle := data (E.D.localEdge i loc.active.1 ⟨v,hv,rfl⟩)
  apply Set.disjoint_left.mpr
  rintro x part ⟨u,hu,rfl⟩
  have lowEnd : G (edge (K.curve f) (K.curve E.b) u)≤G (K.curve E.b) := by
    simp only [edge,map_add,map_smul,smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr firstHit.1.le)]
  apply (not_lt_of_ge lowEnd)
  rcases part with p|p
  · exact strip_above G middle.2.1 (base ▸ firstHit.2.2.le) firstHit.2.1 hm _ p
  · exact strip_above G middle.2.1 le_rfl lastHit.2.1 hm _ p

theorem terminal_cap_clear_of_both_sectors (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t) {η : ℝ} (hp : 0<η) :
    ∃ f∈Ioo (max i (t-η)) t, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      r<f ∧ f<E.b ∧
      (∃ J : Space ≃ₜ Space, (∀ x∉ball (K.curve t) η, J x=x) ∧
        (∀ u∈Icc E.a f, J (K.curve u)=K.curve u) ∧
        (∀ u∈Icc (0:ℝ) 1, J (edge (K.curve E.b) (K.curve E.a) u)=edge (K.curve E.b) (K.curve E.a) u) ∧
        J '' (K.curve '' Icc f E.b)=edge (K.curve f) (K.curve E.b) '' Icc 0 1) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (r,E.b), simpleClosure K q.1 q.2 →
        ∃ J : Space ≃ₜ Space, (∀ x∉ball (K.curve t) η, J x=x) ∧
          (∀ u∈Icc q.1 f, J (K.curve u)=K.curve u) ∧
          (∀ u∈Icc (0:ℝ) 1, J (edge (K.curve q.2) (K.curve q.1) u)=edge (K.curve q.2) (K.curve q.1) u) ∧
          J '' (K.curve '' Icc f q.2)=edge (K.curve f) (K.curve q.2) '' Icc 0 1) ∧
      ∀ v∈Icc (0:ℝ) 1, ∀ g h : ℝ, h<1 →
        let X := edge (K.curve l) (K.curve r) v
        Disjoint (stripWithSide X (K.curve E.a) (K.curve l) g h ∪
          stripWithSide X (K.curve E.b) (K.curve r) g h)
          (edge (K.curve f) (K.curve E.b) '' Icc 0 1) := by
  obtain ⟨f,hf,ε,ep,info⟩ := terminal_cap_clear_with_frame K span site hp
  refine ⟨f,hf,ε,ep,?_⟩
  intro E loc
  obtain ⟨rf,fb,_,_,physical,near,clear⟩ := info E loc
  exact ⟨rf,fb,physical,near,clear⟩

end Trefoil.OneHole.Extraction
