import TrexagonCompat
import MovingFocusHeights
import MovingFocusConnectors

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

noncomputable def returnedHeight (f : ℝ → ℝ) (s U c x : ℝ) : ℝ :=
  if x ≤ 1 then
    s*((1-(c+(1-c)*x))*U+(c+(1-c)*x)*f s)
  else s*f (x*s)

theorem returnedHeight_connector {f : ℝ → ℝ} {s U c x : ℝ} (hx : x≤1) :
    returnedHeight f s U c x = s*((1-(c+(1-c)*x))*U+(c+(1-c)*x)*f s) := by
  simp [returnedHeight,hx]

theorem returnedHeight_tail {f : ℝ → ℝ} {s U c x : ℝ} (hx : 1≤x) :
    returnedHeight f s U c x = s*f (x*s) := by
  rcases hx.eq_or_lt with rfl|lt
  · simp [returnedHeight]
  · simp [returnedHeight,not_le.mpr lt]

@[simp] theorem returnedHeight_cut (f : ℝ → ℝ) (s U c : ℝ) :
    returnedHeight f s U c 1 = s*f s := by simp [returnedHeight]

private theorem tail_inside {R s x : ℝ} (bound : 2*|s|≤R) (hx : x ∈ Icc (1:ℝ) 2) :
    x*s ∈ Icc (-R) R := by
  have xnon : 0≤x := by linarith [hx.1]
  have small : |x*s|≤R := by
    rw [abs_mul,abs_of_nonneg xnon]
    exact (mul_le_mul_of_nonneg_right hx.2 (abs_nonneg s)).trans bound
  exact abs_le.mp small

theorem returnedHeight_strictMono {f : ℝ → ℝ} {R s U c : ℝ}
    (source : StrictMonoOn f (Icc (-R) R)) (sn : s≠0) (bound : 2*|s|≤R)
    (cutoff : c<1)
    (connector : StrictMono (fun k : ℝ => s*((1-k)*U+k*f s))) :
    StrictMonoOn (returnedHeight f s U c) (Icc (0:ℝ) 2) := by
  have left : StrictMonoOn (returnedHeight f s U c) (Icc (0:ℝ) 1) := by
    intro x hx y hy xy
    rw [returnedHeight_connector hx.2,returnedHeight_connector hy.2]
    apply connector
    nlinarith
  have right : StrictMonoOn (returnedHeight f s U c) (Icc (1:ℝ) 2) := by
    intro x hx y hy xy
    rw [returnedHeight_tail hx.1,returnedHeight_tail hy.1]
    rcases lt_or_gt_of_ne sn with neg|pos
    · exact mul_lt_mul_of_neg_left (source (tail_inside bound hy) (tail_inside bound hx)
        (mul_lt_mul_of_neg_right xy neg)) neg
    · exact mul_lt_mul_of_pos_left (source (tail_inside bound hx) (tail_inside bound hy)
        (mul_lt_mul_of_pos_right xy pos)) pos
  have joined := left.union right (isGreatest_Icc (by norm_num : (0:ℝ)≤1))
    (isLeast_Icc (by norm_num : (1:ℝ)≤2))
  simpa only [Icc_union_Icc_eq_Icc (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤2)] using! joined

theorem returnedHeight_continuousOn {f : ℝ → ℝ} {R s U c : ℝ}
    (source : ContinuousOn f (Icc (-R) R)) (bound : 2*|s|≤R) :
    ContinuousOn (returnedHeight f s U c) (Icc (0:ℝ) 2) := by
  have left : ContinuousOn (returnedHeight f s U c) (Icc (0:ℝ) 1) := by
    apply (show Continuous (fun x : ℝ => s*((1-(c+(1-c)*x))*U+(c+(1-c)*x)*f s)) by
      fun_prop).continuousOn.congr
    intro x hx
    exact returnedHeight_connector hx.2
  have right : ContinuousOn (returnedHeight f s U c) (Icc (1:ℝ) 2) := by
    have comp : ContinuousOn (fun x : ℝ => s*f (x*s)) (Icc (1:ℝ) 2) :=
      continuousOn_const.mul (source.comp (continuous_id.mul continuous_const).continuousOn
        (fun x hx => tail_inside bound hx))
    apply comp.congr
    intro x hx
    exact returnedHeight_tail hx.1
  have joined := left.union_of_isClosed right isClosed_Icc isClosed_Icc
  simpa only [Icc_union_Icc_eq_Icc (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤2)] using! joined

theorem returnedHeight_pos {f : ℝ → ℝ} {s U c : ℝ}
    (mono : StrictMonoOn (returnedHeight f s U c) (Icc (0:ℝ) 2))
    (entry : 0 < s*((1-c)*U+c*f s)) :
    ∀ x ∈ Icc (0:ℝ) 2, 0 < returnedHeight f s U c x := by
  intro x hx
  have atZero : 0 < returnedHeight f s U c 0 := by simpa [returnedHeight] using! entry
  exact atZero.trans_le (mono.monotoneOn ⟨le_rfl,by norm_num⟩ hx hx.1)

theorem cubic_oriented_jet_and_monotonicity {z : ℝ → ℝ} (az : AnalyticAt ℝ z 0)
    (ord : az.order = 3) :
    ∃ e b R : ℝ, (e=1 ∨ e= -1) ∧ 0<b ∧ 0<R ∧ z 0=0 ∧
      Tendsto (fun s => e*z s/s^3) (𝓝[≠] 0) (𝓝 b) ∧
      ∀ δ : ℝ, 0≤δ → StrictMonoOn (fun s => e*z s+δ*s) (Icc (-R) R) := by
  obtain ⟨g,ag,nz,agree⟩ := (az.order_eq_nat_iff (n:=3)).mp ord
  have atZero : z 0=0 := by simpa using! agree.self_of_nhds
  have ratio : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 (g 0)) := by
    apply (ag.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [nhdsWithin_le_nhds agree,self_mem_nhdsWithin] with s eq sn
    change s≠0 at sn
    have repr : z s=s^3*g s := by simpa [smul_eq_mul] using! eq
    rw [repr]
    field_simp
  obtain ⟨e,R,unit,Rpos,mono⟩ := cubic_regularization_strictMono az ord
  have oriented : Tendsto (fun s => e*z s/s^3) (𝓝[≠] 0) (𝓝 (e*g 0)) := by
    simpa [mul_div_assoc] using! tendsto_const_nhds.mul ratio
  have nonnegative : 0≤e*g 0 := by
    apply ge_of_tendsto (oriented.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [Ioo_mem_nhdsGT Rpos] with s hs
    have h := mono 0 le_rfl (show (0:ℝ) ∈ Icc (-R) R by constructor <;> linarith)
      (show s ∈ Icc (-R) R from ⟨by linarith [hs.1],hs.2.le⟩) hs.1
    simp only [zero_mul,add_zero,atZero,mul_zero] at h
    exact (div_pos h (pow_pos hs.1 3)).le
  have nonzero : e*g 0≠0 := by rcases unit with rfl|rfl <;> simpa using! nz
  exact ⟨e,e*g 0,R,unit,lt_of_le_of_ne nonnegative nonzero.symm,Rpos,atZero,oriented,mono⟩

theorem cubic_returned_arcs_uniform {z : ℝ → ℝ} (az : AnalyticAt ℝ z 0)
    (ord : az.order=3) {C c : ℝ} (Cnon : 0≤C) (cpos : 0<c) (clt : c<1) :
    ∃ e r : ℝ, (e=1 ∨ e= -1) ∧ 0<r ∧
      ∀ s : ℝ, 0 < |s| → |s|<r → ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
        ContinuousOn (returnedHeight (fun v => e*z v+δ*v) s U c) (Icc (0:ℝ) 2) ∧
        StrictMonoOn (returnedHeight (fun v => e*z v+δ*v) s U c) (Icc (0:ℝ) 2) ∧
        ∀ x ∈ Icc (0:ℝ) 2, 0 < returnedHeight (fun v => e*z v+δ*v) s U c x := by
  obtain ⟨e,b,R,unit,bpos,Rpos,_,jet,source⟩ := cubic_oriented_jet_and_monotonicity az ord
  have conn := connector_clearance bpos Cnon cpos jet
  have data : ∀ᶠ s in 𝓝 (0:ℝ), AnalyticAt ℝ z s ∧ (s≠0 →
      ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
        StrictMono (fun k : ℝ => s*((1-k)*U+k*(e*z s+δ*s))) ∧
        ∀ k ∈ Icc c 1, 0<s*((1-k)*U+k*(e*z s+δ*s))) := by
    exact az.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp conn)
  obtain ⟨A,Apos,localData⟩ := Metric.mem_nhds_iff.mp data
  let Q := min R (A/2)
  have Qpos : 0<Q := lt_min Rpos (half_pos Apos)
  have QR : Q≤R := min_le_left ..
  have QA : Q<A := lt_of_le_of_lt (min_le_right ..) (half_lt_self Apos)
  have allAnalytic {v : ℝ} (hv : v ∈ Icc (-Q) Q) : AnalyticAt ℝ z v := by
    apply (localData _).1
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hv).trans_lt QA
  refine ⟨e,Q/2,unit,half_pos Qpos,?_⟩
  intro s sn small U δ Ubound δnon
  have sQ : 2*|s|≤Q := by linarith
  have sA : s ∈ ball (0:ℝ) A := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact small.trans ((half_lt_self Qpos).trans QA)
  obtain ⟨connector,entry⟩ := (localData sA).2 (abs_pos.mp sn) U δ Ubound δnon
  have mono : StrictMonoOn (fun v => e*z v+δ*v) (Icc (-Q) Q) :=
    (source δ δnon).mono (by intro v hv; constructor <;> linarith [hv.1,hv.2])
  have cont : ContinuousOn (fun v => e*z v+δ*v) (Icc (-Q) Q) := by
    intro v hv
    exact ((continuousAt_const.mul (allAnalytic hv).continuousAt).add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have joined := returnedHeight_strictMono mono (abs_pos.mp sn) sQ clt connector
  exact ⟨returnedHeight_continuousOn cont sQ,joined,
    returnedHeight_pos joined (entry c ⟨le_rfl,clt.le⟩)⟩

theorem cubic_returned_arcs_uniform_exit {z : ℝ → ℝ} (az : AnalyticAt ℝ z 0)
    (ord : az.order=3) {C c : ℝ} (Cnon : 0≤C) (cpos : 0<c) :
    ∃ e r : ℝ, (e=1 ∨ e= -1) ∧ 0<r ∧
      ∀ κ ∈ Ico c 1, ∀ s : ℝ, 0 < |s| → |s|<r →
      ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
        ContinuousOn (returnedHeight (fun v => e*z v+δ*v) s U κ) (Icc (0:ℝ) 2) ∧
        StrictMonoOn (returnedHeight (fun v => e*z v+δ*v) s U κ) (Icc (0:ℝ) 2) ∧
        ∀ x ∈ Icc (0:ℝ) 2, 0 < returnedHeight (fun v => e*z v+δ*v) s U κ x := by
  obtain ⟨e,b,R,unit,bpos,Rpos,_,jet,source⟩ := cubic_oriented_jet_and_monotonicity az ord
  have conn := connector_clearance bpos Cnon cpos jet
  have data : ∀ᶠ s in 𝓝 (0:ℝ), AnalyticAt ℝ z s ∧ (s≠0 →
      ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
        StrictMono (fun k : ℝ => s*((1-k)*U+k*(e*z s+δ*s))) ∧
        ∀ k ∈ Icc c 1, 0<s*((1-k)*U+k*(e*z s+δ*s))) := by
    exact az.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp conn)
  obtain ⟨A,Apos,localData⟩ := Metric.mem_nhds_iff.mp data
  let Q := min R (A/2)
  have Qpos : 0<Q := lt_min Rpos (half_pos Apos)
  have QR : Q≤R := min_le_left ..
  have QA : Q<A := lt_of_le_of_lt (min_le_right ..) (half_lt_self Apos)
  have allAnalytic {v : ℝ} (hv : v ∈ Icc (-Q) Q) : AnalyticAt ℝ z v := by
    apply (localData _).1
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hv).trans_lt QA
  refine ⟨e,Q/2,unit,half_pos Qpos,?_⟩
  intro κ hκ s sn small U δ Ubound δnon
  have sQ : 2*|s|≤Q := by linarith
  have sA : s ∈ ball (0:ℝ) A := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact small.trans ((half_lt_self Qpos).trans QA)
  obtain ⟨connector,entry⟩ := (localData sA).2 (abs_pos.mp sn) U δ Ubound δnon
  have mono : StrictMonoOn (fun v => e*z v+δ*v) (Icc (-Q) Q) :=
    (source δ δnon).mono (by intro v hv; constructor <;> linarith [hv.1,hv.2])
  have cont : ContinuousOn (fun v => e*z v+δ*v) (Icc (-Q) Q) := by
    intro v hv
    exact ((continuousAt_const.mul (allAnalytic hv).continuousAt).add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have joined := returnedHeight_strictMono mono (abs_pos.mp sn) sQ hκ.2 connector
  exact ⟨returnedHeight_continuousOn cont sQ,joined,
    returnedHeight_pos joined (entry κ ⟨hκ.1,hκ.2.le⟩)⟩

theorem normalize_returned_height {f : ℝ → ℝ}
    (cont : ContinuousOn f (Icc (0:ℝ) 2)) (mono : StrictMonoOn f (Icc (0:ℝ) 2)) :
    ∃ h : C(Time,Time), StrictMono h ∧ h 0=0 ∧ h 1=1 ∧
      (∀ u : Time, (h u : ℝ) = (f (2*(u:ℝ))-f 0)/(f 2-f 0)) ∧
      ∃ H : Time ≃ₜ Time, ∀ u, H u=h u := by
  have ends : f 0<f 2 := mono ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num)
  have dp : 0<f 2-f 0 := sub_pos.mpr ends
  have inDomain (u : Time) : 2*(u:ℝ) ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith [u.2.1],by linarith [u.2.2]⟩
  let hfun (u : Time) : Time := ⟨(f (2*(u:ℝ))-f 0)/(f 2-f 0),by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (mono.monotoneOn ⟨le_rfl,by norm_num⟩
        (inDomain u) (inDomain u).1)) dp.le
    · apply (div_le_one dp).mpr
      exact sub_le_sub_right (mono.monotoneOn (inDomain u) ⟨by norm_num,le_rfl⟩ (inDomain u).2) _⟩
  have ch : Continuous hfun := by
    apply Continuous.subtype_mk
    have cc : Continuous (fun u : Time => f (2*(u:ℝ))) :=
      cont.comp_continuous (continuous_const.mul continuous_subtype_val) inDomain
    exact (cc.sub continuous_const).div_const _
  let h : C(Time,Time) := ⟨hfun,ch⟩
  have mh : StrictMono h := by
    intro u v uv
    change (f (2*(u:ℝ))-f 0)/(f 2-f 0) < (f (2*(v:ℝ))-f 0)/(f 2-f 0)
    apply (div_lt_div_iff_of_pos_right dp).mpr
    apply sub_lt_sub_right
    exact mono (inDomain u) (inDomain v) (mul_lt_mul_of_pos_left uv (by norm_num))
  have hzero : h 0=0 := by apply Subtype.ext; simp [h,hfun]
  have hone : h 1=1 := by apply Subtype.ext; simp [h,hfun,dp.ne']
  exact ⟨h,mh,hzero,hone,fun _ => rfl,height_parameter h mh hzero hone⟩

end Trefoil.MovingFocus
