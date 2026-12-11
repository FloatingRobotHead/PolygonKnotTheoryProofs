import TrexagonCompat
import FocusCasesSampling
import MovingFocusConnectors

namespace Trefoil.FocusCases
open Set Filter Metric Cone
open scoped Topology
noncomputable section

theorem lateral_quadratic_height_bound {K : AnalyticKnot} {τ x p : ℝ}
    (G : LateralHit K τ x p) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ u : ℝ in 𝓝 0,
      |K.curve (τ+u) 2| ≤ M*(K.curve (τ+u) 1)^2 := by
  let v := |G.velocity 0|/2
  let H := |G.height 0|+1
  let M := H/v^2
  have vp : 0<v := half_pos (abs_pos.mpr G.transverse)
  have Hp : 0<H := by dsimp [H]; positivity
  have Mp : 0<M := div_pos Hp (sq_pos_of_pos vp)
  have velocity : ∀ᶠ u in 𝓝 (0:ℝ), v < |G.velocity u| :=
    G.vel_cont.abs.eventually (Ioi_mem_nhds
      (show v < |G.velocity 0| from half_lt_self (abs_pos.mpr G.transverse)))
  have height : ∀ᶠ u in 𝓝 (0:ℝ), |G.height u|<H :=
    G.ht_cont.abs.eventually (Iio_mem_nhds (show |G.height 0|<H from lt_add_one _))
  refine ⟨M,Mp,?_⟩
  filter_upwards [velocity,height,G.germ] with u vBound hBound germ
  have vSq : v^2≤(G.velocity u)^2 := by
    simpa only [sq_abs] using! pow_le_pow_left₀ vp.le vBound.le 2
  have scale : M*v^2=H := div_mul_cancel₀ _ (sq_pos_of_pos vp).ne'
  have bound : |G.height u|≤M*(G.velocity u)^2 :=
    hBound.le.trans (scale ▸ mul_le_mul_of_nonneg_left vSq Mp.le)
  rw [germ.2,germ.1]
  calc
    |u^2*G.height u|=u^2*|G.height u| := by rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
    _≤u^2*(M*(G.velocity u)^2) := mul_le_mul_of_nonneg_left bound (sq_nonneg u)
    _=M*(u*G.velocity u)^2 := by ring

theorem connector_quartic_gap {z : ℝ → ℝ} {b C D c : ℝ}
    (bp : 0<b) (Cn : 0≤C) (Dn : 0≤D) (cp : 0<c)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ U Z δ k : ℝ,
      |U|≤C*s^4 → |Z|≤D*s^4 → 0≤δ → k∈Icc c 1 →
      0<s*((1-k)*U+k*(z s+δ*s)-Z) := by
  have bound := MovingFocus.regularized_height_sign z bp (C:=1) zero_le_one
    (div_nonneg (add_nonneg Dn Cn) cp.le) jet
  filter_upwards [bound] with s good
  intro U Z δ k outer spectator nonneg fraction
  have kp : 0<k := cp.trans_le fraction.1
  have numerator : |Z-(1-k)*U|≤(D+C)*s^4 := by
    calc
      |Z-(1-k)*U|≤|Z|+|(1-k)*U| := by simpa only [sub_eq_add_neg,abs_neg] using! abs_add_le Z (-((1-k)*U))
      _≤D*s^4+C*s^4 := by
        apply add_le_add spectator
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr fraction.2)]
        exact (mul_le_of_le_one_left (abs_nonneg U) (by linarith : 1-k≤1)).trans outer
      _=(D+C)*s^4 := by ring
  have small : |(Z-(1-k)*U)/k|≤((D+C)/c)*(s^2)^2 := by
    rw [abs_div,abs_of_pos kp]
    calc
      |Z-(1-k)*U|/k≤((D+C)*s^4)/k := div_le_div_of_nonneg_right numerator kp.le
      _≤((D+C)*s^4)/c :=
        div_le_div_of_nonneg_left (mul_nonneg (add_nonneg Dn Cn) (by positivity)) cp fraction.1
      _=((D+C)/c)*(s^2)^2 := by ring
  have signed := good (s^2) ((Z-(1-k)*U)/k) δ
    (by rw [abs_of_nonneg (sq_nonneg s),one_mul]) small nonneg
  have identity : s*((1-k)*U+k*(z s+δ*s)-Z)=
      k*(s*(z s+δ*s-(Z-(1-k)*U)/k)) := by
    have cancel : k*((Z-(1-k)*U)/k)=Z-(1-k)*U := mul_div_cancel₀ _ kp.ne'
    linear_combination s*cancel
  rw [identity]
  exact mul_pos kp signed

def regularizedFocalPoint (K : AnalyticKnot) (focus e δ s : ℝ) : Space :=
  !₂[K.curve (focus+s) 0,K.curve (focus+s) 1,K.curve (focus+s) 2+δ*e*s]

theorem focal_connector_lateral_height_gap {K : AnalyticKnot}
    {focus p τ x e C D c : ℝ} (F : FocalHit K focus p)
    (G : LateralHit K τ x p) (unit : e=1 ∨ e= -1)
    (orientation : 0<e*F.vertical 0) (Cn : 0≤C) (Dn : 0≤D) (cp : 0<c) :
    ∃ r>0, ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ (outer : Space) (δ k u : ℝ),
      |outer 1|≤C*s^2 → |outer 2|≤D*s^4 → 0≤δ → k∈Icc c 1 → |u|<r →
      (edge outer (regularizedFocalPoint K focus e δ s) k) 1=K.curve (τ+u) 1 →
      0<s*(e*((edge outer (regularizedFocalPoint K focus e δ s) k) 2-K.curve (τ+u) 2)) := by
  obtain ⟨M,Mp,nearG⟩ := lateral_quadratic_height_bound G
  obtain ⟨r,rp,valid⟩ := Metric.mem_nhds_iff.mp nearG
  let B := |F.lateral 0|+1
  have Bp : 0<B := by dsimp [B]; positivity
  have nearF : ∀ᶠ s in 𝓝 (0:ℝ), |F.lateral s|<B :=
    F.lat_cont.abs.eventually (Iio_mem_nhds (show |F.lateral 0|<B from lt_add_one _))
  have jet : Tendsto (fun s => (e*K.curve (focus+s) 2)/s^3)
      (𝓝[≠] 0) (𝓝 (e*F.vertical 0)) := by
    have lim : Tendsto (fun s => e*F.vertical s) (𝓝[≠] 0) (𝓝 (e*F.vertical 0)) :=
      (F.vert_cont.tendsto.mono_left nhdsWithin_le_nhds).const_mul e
    apply Tendsto.congr' _ lim
    filter_upwards [F.germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s germ nonzero
    have sn : s≠0 := nonzero
    rw [germ.2]
    field_simp [pow_ne_zero 3 sn] <;> ring
  have clear := connector_quartic_gap orientation Dn
    (mul_nonneg Mp.le (sq_nonneg (C+B))) cp jet
  have absE : |e|=1 := by rcases unit with rfl|rfl <;> norm_num
  refine ⟨r,rp,?_⟩
  filter_upwards [clear,F.germ.filter_mono nhdsWithin_le_nhds,
    nearF.filter_mono nhdsWithin_le_nhds] with s gap germ small
  intro outer δ k u outY outZ delta fraction near projected
  have k0 : 0≤k := (cp.trans_le fraction.1).le
  have cutY : |K.curve (focus+s) 1|≤B*s^2 := by
    rw [germ.1,abs_mul,abs_of_nonneg (sq_nonneg s)]
    simpa only [mul_comm] using! mul_le_mul_of_nonneg_left small.le (sq_nonneg s)
  have coordY : (edge outer (regularizedFocalPoint K focus e δ s) k) 1=
      (1-k)*outer 1+k*K.curve (focus+s) 1 := by simp [edge,regularizedFocalPoint]
  have coordZ : (edge outer (regularizedFocalPoint K focus e δ s) k) 2=
      (1-k)*outer 2+k*(K.curve (focus+s) 2+δ*e*s) := by simp [edge,regularizedFocalPoint]
  have connY : |(edge outer (regularizedFocalPoint K focus e δ s) k) 1|≤(C+B)*s^2 := by
    rw [coordY]
    calc
      |(1-k)*outer 1+k*K.curve (focus+s) 1|≤
          |(1-k)*outer 1|+|k*K.curve (focus+s) 1| := abs_add_le _ _
      _≤C*s^2+B*s^2 := by
        apply add_le_add
        · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr fraction.2)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1-k≤1)).trans outY
        · rw [abs_mul,abs_of_nonneg k0]
          exact (mul_le_of_le_one_left (abs_nonneg _) fraction.2).trans cutY
      _=(C+B)*s^2 := by ring
  have sourceY : |K.curve (τ+u) 1|≤(C+B)*s^2 := projected ▸ connY
  have squareY : (K.curve (τ+u) 1)^2≤(C+B)^2*s^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) sourceY 2
    rw [sq_abs] at h
    convert! h using 1 <;> ring
  have sourceZ : |K.curve (τ+u) 2|≤(M*(C+B)^2)*s^4 := by
    have localBound : |K.curve (τ+u) 2|≤M*(K.curve (τ+u) 1)^2 :=
      valid (by simpa [mem_ball,Real.dist_eq] using! near)
    exact localBound.trans (by convert! mul_le_mul_of_nonneg_left squareY Mp.le using 1 <;> ring)
  have signed := gap (e*outer 2) (e*K.curve (τ+u) 2) δ k
    (by simpa only [abs_mul,absE,one_mul] using! outZ)
    (by simpa only [abs_mul,absE,one_mul] using! sourceZ) delta fraction
  have identity : e*((edge outer (regularizedFocalPoint K focus e δ s) k) 2-K.curve (τ+u) 2)=
      (1-k)*(e*outer 2)+k*(e*K.curve (focus+s) 2+δ*s)-e*K.curve (τ+u) 2 := by
    rw [coordZ]
    rcases unit with rfl|rfl <;> ring
  rwa [identity]

theorem focal_connector_avoids_lateral_source {K : AnalyticKnot}
    {focus p τ x e C D c : ℝ} (F : FocalHit K focus p)
    (G : LateralHit K τ x p) (unit : e=1 ∨ e= -1)
    (orientation : 0<e*F.vertical 0) (Cn : 0≤C) (Dn : 0≤D) (cp : 0<c) :
    ∃ r>0, ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ (outer : Space) (δ : ℝ),
      |outer 1|≤C*s^2 → |outer 2|≤D*s^4 → 0≤δ →
      Disjoint (edge outer (regularizedFocalPoint K focus e δ s) '' Icc c 1)
        (K.curve '' Ioo (τ-r) (τ+r)) := by
  obtain ⟨r,rp,near⟩ := focal_connector_lateral_height_gap F G unit orientation Cn Dn cp
  refine ⟨r,rp,?_⟩
  filter_upwards [near] with s clear
  intro outer δ outY outZ delta
  apply disjoint_left.mpr
  rintro point ⟨k,hk,rfl⟩ ⟨v,hv,meet⟩
  have small : |v-τ|<r := abs_lt.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have projected : (edge outer (regularizedFocalPoint K focus e δ s) k) 1=
      K.curve (τ+(v-τ)) 1 := by simpa using! congrArg (fun q : Space => q 1) meet.symm
  have sign := clear outer δ k (v-τ) outY outZ delta hk small projected
  have height : (edge outer (regularizedFocalPoint K focus e δ s) k) 2=
      K.curve (τ+(v-τ)) 2 := by simpa using! congrArg (fun q : Space => q 2) meet.symm
  rw [height,sub_self,mul_zero,mul_zero] at sign
  exact (lt_irrefl (0:ℝ)) sign

theorem focal_connector_avoids_finite_lateral_sources {K : AnalyticKnot}
    {focus p e C D c : ℝ} (F : FocalHit K focus p)
    {ι : Type*} [Finite ι] (τ x : ι → ℝ)
    (G : ∀ j, LateralHit K (τ j) (x j) p) (unit : e=1 ∨ e= -1)
    (orientation : 0<e*F.vertical 0) (Cn : 0≤C) (Dn : 0≤D) (cp : 0<c) :
    ∃ r : ι → ℝ, (∀ j,0<r j) ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ),
      ∀ (outer : Space) (δ : ℝ), |outer 1|≤C*s^2 → |outer 2|≤D*s^4 → 0≤δ →
        Disjoint (edge outer (regularizedFocalPoint K focus e δ s) '' Icc c 1)
          (⋃ j, K.curve '' Ioo (τ j-r j) (τ j+r j)) := by
  choose r positive near using fun j =>
    focal_connector_avoids_lateral_source F (G j) unit orientation Cn Dn cp
  refine ⟨r,positive,?_⟩
  filter_upwards [eventually_all.mpr near] with s clear
  intro outer δ outY outZ delta
  exact disjoint_iUnion_right.mpr (fun j => clear j outer δ outY outZ delta)

end
end Trefoil.FocusCases
