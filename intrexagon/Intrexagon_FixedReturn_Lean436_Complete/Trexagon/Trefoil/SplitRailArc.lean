import TrexagonCompat
import Trefoil.CommonSurgery
import Mathlib.Analysis.Normed.Module.Connected

namespace Trefoil.Tangle
open Set Metric Filter Topology
open scoped Topology
noncomputable section
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩

private theorem first_last_levels (f : C(Time,ℝ)) {l h : ℝ}
    (start : f 0<l) (lh : l<h) (finish : h<f 1) :
    ∃ a b : Time, 0<a ∧ a<b ∧ b<1 ∧ f a=l ∧ f b=h ∧
      (∀ t<a, f t<l) ∧ ∀ t>b, h<f t := by
  have root (v : ℝ) (low : f 0≤v) (high : v≤f 1) : {t | f t=v}.Nonempty :=
    intermediate_value_univ (0:Time) 1 f.continuous ⟨low,high⟩
  obtain ⟨a,fa,minimal⟩ := (isClosed_eq f.continuous continuous_const).isCompact.exists_isLeast
    (root l start.le (lh.trans finish).le)
  obtain ⟨b,fb,maximal⟩ := (isClosed_eq f.continuous continuous_const).isCompact.exists_isGreatest
    (root h (start.trans lh).le finish.le)
  change f a=l at fa
  change f b=h at fb
  have iv {x y : Time} (xy : x≤y) {v : ℝ} (hv : v∈Icc (f x) (f y)) :
      ∃ t∈Icc x y, f t=v := by
    let clip := projIcc (0:ℝ) 1 zero_le_one
    have co : Continuous (f ∘ clip) := f.continuous.comp (LipschitzWith.projIcc zero_le_one).continuous
    have ends : v∈Icc ((f ∘ clip) x.val) ((f ∘ clip) y.val) := by simpa [clip,projIcc_val] using! hv
    obtain ⟨z,hz,root⟩ := intermediate_value_Icc (show x.val≤y.val from xy) co.continuousOn ends
    let t : Time := ⟨z,x.property.1.trans hz.1,hz.2.trans y.property.2⟩
    refine ⟨t,hz,?_⟩
    simpa only [Function.comp_apply,clip,show z=t.val from rfl,projIcc_val] using! root
  have before (t : Time) (lt : t<a) : f t<l := by
    by_contra! large
    obtain ⟨u,hu,fu⟩ := iv (x:=0) (y:=t) t.property.1 ⟨start.le,large⟩
    exact (not_le_of_gt lt) ((minimal fu).trans hu.2)
  have after (t : Time) (lt : b<t) : h<f t := by
    apply lt_of_not_ge
    intro small
    obtain ⟨u,hu,fu⟩ := iv (x:=t) (y:=1) t.property.2 ⟨small,finish.le⟩
    exact (not_le_of_gt lt) (hu.1.trans (maximal fu))
  have ab : a<b := by
    rcases lt_trichotomy a b with lt|eq|gt
    · exact lt
    · exact (lh.ne (fa.symm.trans (eq ▸ fb))).elim
    · exact (not_le_of_gt (before b gt) (fb.symm ▸ lh.le)).elim
  exact ⟨a,b,lt_of_le_of_ne a.property.1 (fun eq => start.ne (eq ▸ fa)),ab,
    lt_of_le_of_ne b.property.2 (fun eq => finish.ne' (eq ▸ fb)),fa,fb,before,after⟩

private theorem shell_bridge {p q : Space} {l r h : ℝ}
    (lp : 0<l) (lr : l<r) (rh : r<h) (np : ‖p‖=l) (nq : ‖q‖=h) :
    ∃ (B : C(ℝ,Space)) (u : Space), ‖u‖=1 ∧ B l=p ∧ B h=q ∧
      (∀ x, 0≤x → ‖B x‖=x) ∧ ∀ᶠ x in 𝓝 r, B x=x • u := by
  let u := l⁻¹ • p
  let v := h⁻¹ • q
  have hp := lp.trans (lr.trans rh)
  have nu : ‖u‖=1 := by simp [u,norm_smul,np,Real.norm_of_nonneg (inv_nonneg.mpr lp.le),lp.ne']
  have nv : ‖v‖=1 := by simp [v,norm_smul,nq,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have dim : 1<Module.rank ℝ Space := Module.one_lt_rank_of_one_lt_finrank (by simp [finrank_euclideanSpace_fin])
  obtain ⟨P,on⟩ := (isPathConnected_sphere dim (0:Space) zero_le_one).joinedIn u
    (mem_sphere_zero_iff_norm.mpr nu) v (mem_sphere_zero_iff_norm.mpr nv)
  let m := (r+h)/2
  have rm : r<m := by dsimp [m]; linarith
  have mh : m<h := by dsimp [m]; linarith
  let t (x : ℝ) := projIcc (0:ℝ) 1 zero_le_one ((x-m)/(h-m))
  have ct : Continuous t := (LipschitzWith.projIcc zero_le_one).continuous.comp
    ((continuous_id.sub continuous_const).div_const _)
  let B : C(ℝ,Space) := ⟨fun x => x • P (t x),continuous_id.smul (P.continuous.comp ct)⟩
  have first (x : ℝ) (hx : x≤m) : t x=0 := projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr mh.le))
  have last : t h=1 := projIcc_of_right_le _ (by rw [div_self (sub_ne_zero.mpr mh.ne')])
  refine ⟨B,u,nu,?_,?_,?_,?_⟩
  · change l • P (t l)=p
    rw [first l (lr.trans rm).le,P.source]; simp [u,smul_smul,lp.ne']
  · change h • P (t h)=q
    rw [last,P.target]; simp [v,smul_smul,hp.ne']
  · intro x hx
    change ‖x • P (t x)‖=_
    rw [norm_smul,Real.norm_of_nonneg hx,mem_sphere_zero_iff_norm.mp (on _),mul_one]
  · filter_upwards [eventually_lt_nhds rm] with x hx
    change x • P (t x)=_
    rw [first x hx.le,P.source]

private theorem replace_middle_in_shell (γ : C(Time,Space)) (inj : Function.Injective γ)
    {l r h : ℝ} (lp : 0<l) (lr : l<r) (rh : r<h) (start : ‖γ 0‖<l) (finish : h<‖γ 1‖) :
    ∃ (A : C(Time,Space)) (c : Time) (u : Space) (slope : ℝ),
      IsEmbedding A ∧ A =ᶠ[𝓝 0] γ ∧ A =ᶠ[𝓝 1] γ ∧
      (∀ t, A t=γ t ∨ ‖A t‖∈Icc l h) ∧ (∀ t, ‖A t‖=r ↔ t=c) ∧
      c.val∈Ioo (0:ℝ) 1 ∧ ‖u‖=1 ∧ 0<slope ∧
      ∀ᶠ t in 𝓝 c, A t=(r+slope*(t.val-c.val)) • u := by
  obtain ⟨a,b,ap,ab,b1,fa,fb,first,last⟩ :=
    first_last_levels (⟨fun t => ‖γ t‖,γ.continuous.norm⟩ : C(Time,ℝ)) start (lr.trans rh) finish
  change ‖γ a‖=l at fa
  change ‖γ b‖=h at fb
  obtain ⟨B,u,unit,Bl,Bh,radius,line⟩ := shell_bridge lp lr rh fa fb
  let slope := (h-l)/(b.val-a.val)
  have ba : 0<b.val-a.val := sub_pos.mpr ab
  have sp : 0<slope := div_pos (sub_pos.mpr (lr.trans rh)) ba
  let x (t : Time) := l+slope*(t.val-a.val)
  have cx : Continuous x := continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  have xa : x a=l := by simp [x]
  have xb : x b=h := by simp [x,slope,ba.ne']
  have mono : StrictMono x := fun t s ts => add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (show t.val<s.val from ts) _) sp) _
  let mid (t : Time) := B (x t)
  have cm : Continuous mid := B.continuous.comp cx
  let tail (t : Time) := if b≤t then γ t else mid t
  have ct : Continuous tail := continuous_if_le continuous_const continuous_id γ.continuous.continuousOn
    cm.continuousOn (by intro t eq; obtain rfl : b=t := eq; exact (xb ▸ Bh).symm)
  let A : C(Time,Space) := ⟨fun t => if t≤a then γ t else tail t,
    continuous_if_le continuous_id continuous_const γ.continuous.continuousOn ct.continuousOn
      (by intro t eq; obtain rfl : t=a := eq; simp only [tail,if_neg (not_le_of_gt ab)]; exact (xa ▸ Bl).symm)⟩
  have low {t : Time} (ht : t≤a) : A t=γ t := if_pos ht
  have high {t : Time} (ht : b≤t) : A t=γ t := by simp [A,tail,not_le_of_gt (ab.trans_le ht),ht]
  have middle {t : Time} (ht : t∈Icc a b) : A t=B (x t) := by
    rcases ht.1.eq_or_lt with eq|lt
    · subst t; rw [low le_rfl,xa,Bl]
    rcases ht.2.eq_or_lt with eq|lt'
    · subst t; rw [high le_rfl,xb,Bh]
    · simp [A,tail,mid,not_le_of_gt lt,not_le_of_gt lt']
  have inside {t : Time} (ht : t∈Icc a b) : x t∈Icc l h :=
    ⟨xa ▸ mono.monotone ht.1,xb ▸ mono.monotone ht.2⟩
  have nm {t : Time} (ht : t∈Icc a b) : ‖A t‖=x t := by rw [middle ht,radius _ (lp.le.trans (inside ht).1)]
  have left {t : Time} (ht : t<a) : ‖A t‖<l := by rw [low ht.le]; exact first t ht
  have right {t : Time} (ht : b<t) : h<‖A t‖ := by rw [high ht.le]; exact last t ht
  have classify {t : Time} (ht : t∉Icc a b) : t<a ∨ b<t := by
    by_cases low : a≤t
    · exact .inr (lt_of_not_ge (fun up => ht ⟨low,up⟩))
    · exact .inl (lt_of_not_ge low)
  have original {t : Time} (ht : t∉Icc a b) : A t=γ t :=
    (classify ht).elim (fun lt => low lt.le) (fun gt => high gt.le)
  have band {t : Time} : ‖A t‖∈Icc l h ↔ t∈Icc a b := by
    constructor
    · intro hv; apply Classical.byContradiction; intro hmem
      exact (classify hmem).elim (fun lt => not_le_of_gt (left lt) hv.1) (fun gt => not_le_of_gt (right gt) hv.2)
    · intro ht; rw [nm ht]; exact inside ht
  have embedded : IsEmbedding A := (A.continuous.isClosedEmbedding (by
    intro t s eq
    have same : t∈Icc a b ↔ s∈Icc a b := by rw [←band,←band,eq]
    by_cases ht : t∈Icc a b
    · exact mono.injective ((nm ht).symm.trans ((congrArg norm eq).trans (nm (same.mp ht))))
    · exact inj ((original ht).symm.trans (eq.trans (original (mt same.mpr ht)))))).isEmbedding
  obtain ⟨c,root⟩ := intermediate_value_univ a b cx
    (show r∈Icc (x a) (x b) by rw [xa,xb]; exact ⟨lr.le,rh.le⟩)
  have ac : a<c := mono.lt_iff_lt.mp (by rw [xa,root]; exact lr)
  have cb : c<b := mono.lt_iff_lt.mp (by rw [xb,root]; exact rh)
  refine ⟨A,c,u,slope,embedded,(eventually_lt_nhds ap).mono (fun t ht => low ht.le),
    (eventually_gt_nhds b1).mono (fun t ht => high ht.le),fun t =>
      (em (t∈Icc a b)).elim (fun ht => .inr (band.mpr ht)) (fun ht => .inl (original ht)),?_,
    ⟨ap.trans ac,cb.trans b1⟩,unit,sp,?_⟩
  · intro t; constructor
    · intro eq
      exact mono.injective (((nm (band.mp (eq ▸ ⟨lr.le,rh.le⟩))).symm.trans eq).trans root.symm)
    · rintro rfl; exact (nm ⟨ac.le,cb.le⟩).trans root
  · have atC : ∀ᶠ t in 𝓝 c, B (x t)=x t • u := cx.continuousAt.eventually (root.symm ▸ line)
    filter_upwards [atC,isOpen_Ioo.mem_nhds ⟨ac,cb⟩] with t hg ht
    rw [middle (Ioo_subset_Icc_self ht),hg]
    apply congrArg (fun z : ℝ => z • u)
    rw [←root]; unfold x; ring

theorem arc_through_split_sphere {S T : Set Space} (cs : IsCompact S) (ct : IsCompact T)
    (W : Space ≃ₜ Space) {r : ℝ} (inside : MapsTo W S (ball 0 r))
    (outside : MapsTo W T (closedBall 0 r)ᶜ) (γ : C(Time,Space)) (inj : Function.Injective γ)
    (p : γ 0∈S) (q : γ 1∈T) (off : ∀ t, γ t∈S∪T → t=0 ∨ t=1) :
    ∃ (A : C(Time,Space)) (c : Time) (u : Space) (slope : ℝ), IsEmbedding A ∧
      A =ᶠ[𝓝 0] γ ∧ A =ᶠ[𝓝 1] γ ∧ (∀ t, A t∈S∪T ↔ t=0 ∨ t=1) ∧
      (∀ t, W (A t)∈sphere 0 r ↔ t=c) ∧ c.val∈Ioo (0:ℝ) 1 ∧ ‖u‖=1 ∧ 0<slope ∧
      ∀ᶠ t in 𝓝 c, W (A t)=(r+slope*(t.val-c.val)) • u := by
  obtain ⟨x,hx,maxi⟩ := cs.exists_isMaxOn ⟨_,p⟩ W.continuous.norm.continuousOn
  obtain ⟨y,hy,mini⟩ := ct.exists_isMinOn ⟨_,q⟩ W.continuous.norm.continuousOn
  have xr := mem_ball_zero_iff.mp (inside hx)
  have ry := lt_of_not_ge (fun le => outside hy (mem_closedBall_zero_iff.mpr le))
  let l := (‖W x‖+r)/2
  let h := (r+‖W y‖)/2
  have xl : ‖W x‖<l := by dsimp [l]; linarith
  have lr : l<r := by dsimp [l]; linarith
  have rh : r<h := by dsimp [h]; linarith
  have hy' : h<‖W y‖ := by dsimp [h]; linarith
  let G : C(Time,Space) := ⟨fun t => W (γ t),W.continuous.comp γ.continuous⟩
  obtain ⟨B,c,u,slope,embed,left,right,clear,hits,ci,unit,pos,straight⟩ :=
    replace_middle_in_shell G (W.injective.comp inj) ((norm_nonneg _).trans_lt xl) lr rh
      ((maxi p).trans_lt xl) (hy'.trans_le (mini q))
  let A : C(Time,Space) := ⟨fun t => W.symm (B t),W.symm.continuous.comp B.continuous⟩
  have recover (t : Time) : W (A t)=B t := W.apply_symm_apply _
  have eqOn {t : Time} (eq : B t=G t) : A t=γ t := W.injective ((recover _).trans eq)
  refine ⟨A,c,u,slope,W.symm.isEmbedding.comp embed,left.mono (fun _ => eqOn),
    right.mono (fun _ => eqOn),?_,fun t => by rw [recover,mem_sphere_zero_iff_norm]; exact hits t,
    ci,unit,pos,straight.mono (fun t ht => (recover t).trans ht)⟩
  intro t
  constructor
  · intro mem
    rcases clear t with eq| shell
    · exact off t (eqOn eq ▸ mem)
    · rw [←recover] at shell
      rcases mem with m|m
      · exact False.elim (not_le_of_gt ((maxi m).trans_lt xl) shell.1)
      · exact False.elim (not_le_of_gt (hy'.trans_le (mini m)) shell.2)
  · rintro (rfl|rfl)
    · rw [eqOn left.self_of_nhds]; exact .inl p
    · rw [eqOn right.self_of_nhds]; exact .inr q

theorem MarkedCrossingChart.split_rail_replacement {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ),
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      let rail := fun z : Time => C.box s ((unitInterval.symm z).val,0)
      ∃ (A : C(Time,Space)) (c : Time) (u : Space) (slope : ℝ), IsEmbedding A ∧
        A =ᶠ[𝓝 0] rail ∧ A =ᶠ[𝓝 1] rail ∧
        (∀ z, A z∈range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) ↔ z=0 ∨ z=1) ∧
        (∀ z, W (A z)∈sphere 0 r ↔ z=c) ∧ c.val∈Ioo (0:ℝ) 1 ∧ ‖u‖=1 ∧ 0<slope ∧
        ∀ᶠ z in 𝓝 c, W (A z)=(r+slope*(z.val-c.val)) • u := by
  filter_upwards [C.common_oriented_surgery,C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds] with s info tr
  intro W r first last
  let rev := unitInterval.symmHomeomorph
  let rail : C(Time,Space) := ⟨fun z => C.box s ((rev z).val,0),
    (C.box s).continuous.comp ((continuous_subtype_val.comp rev.continuous).prodMk continuous_const)⟩
  have inj : Function.Injective rail := fun a b eq => rev.injective (Subtype.ext (congrArg Prod.fst ((C.box s).injective eq)))
  obtain ⟨_,_,side⟩ := info 0 (by norm_num)
  have mem (e : Bool) (z : Time) : rail z∈range (C.smoothingCircle s e) ↔ rev z=MarkedCrossingChart.face e := by
    simpa [rail,chordBand] using! side e (rev z,0)
  have r0 : rev 0=1 := unitInterval.symm_zero
  have r1 : rev 1=0 := unitInterval.symm_one
  apply arc_through_split_sphere (isCompact_range (tr.1 false).1.continuous)
    (isCompact_range (tr.1 true).1.continuous) W first last rail inj ((mem false 0).mpr r0) ((mem true 1).mpr r1)
  intro z hz
  exact hz.elim (fun h => .inl (rev.injective (((mem false z).mp h).trans r0.symm)))
    (fun h => .inr (rev.injective (((mem true z).mp h).trans r1.symm)))

end
end Trefoil.Tangle
