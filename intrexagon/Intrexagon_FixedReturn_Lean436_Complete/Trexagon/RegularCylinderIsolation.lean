import TrexagonCompat
import RegularScaledSupport
import RegularGraphStability
import GoodPlaneExtraction

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

theorem shear_unique {x p : ℝ} (G : LateralHit K i x p)
    (B C : LateralGraphBox K i) : B.shear=C.shear := by
  have value (D : LateralGraphBox K i) :
      deriv (fun s => K.curve s 0) i+D.shear*G.velocity 0=1 := by
    have h := ((K.coordAt 0 i).differentiableAt.hasDerivAt.add
      (G.hasDerivAt_transverse.const_mul D.shear)).deriv
    exact h.symm.trans D.slope
  have eq : (B.shear-C.shear)*G.velocity 0=0 := by
    linear_combination value B-value C
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right G.transverse)

theorem front_left (B : LateralGraphBox K i) : B.front B.l=B.L := by
  have h := B.longitudinal 0
  rw [B.source_start] at h
  simpa [front] using! h

theorem front_right (B : LateralGraphBox K i) : B.front B.r=B.R := by
  have h := B.longitudinal 1
  rw [B.source_stop] at h
  simpa [front] using! h

theorem front_strictMono (B : LateralGraphBox K i) :
    StrictMonoOn B.front (Icc B.l B.r) := by
  intro s hs t ht st
  have h := B.source_secant s hs t ht st
  change (1/2)*(t-s)  ≤  B.front t-B.front s at h
  linarith

noncomputable def closedCylinder (B : LateralGraphBox K i) (ρ : ℝ) : Set Space :=
  {v | (B.chart v).1 ∈ Icc (0:ℝ) 1 ∧ ‖(B.chart v).2‖  ≤  ρ}

theorem cylinder_outside_of_not_mem (B : LateralGraphBox K i)
    {ρ : ℝ} (hp : 0 < ρ) {v : Space} (off : v∉B.closedCylinder ρ) :
    v∈RegularResolution.cylinderExterior (B.scaledChart ρ hp).symm := by
  rw [B.scaled_cylinder_exterior hp]
  by_contra h
  push_neg at h
  exact off ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.le⟩

theorem closedCylinder_longitudinal (B : LateralGraphBox K i)
    {ρ : ℝ} {v : Space} (hv : v∈B.closedCylinder ρ) :
    v 0+B.shear*v 1 ∈ Icc B.L B.R := by
  have lo := hv.1.1
  have hi := hv.1.2
  change 0  ≤  (v 0+B.shear*v 1-B.L)/(B.R-B.L) at lo
  change (v 0+B.shear*v 1-B.L)/(B.R-B.L)  ≤  1 at hi
  have pos : 0 < B.R-B.L := sub_pos.mpr B.gap
  have h := mul_nonneg lo pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  have k := (div_le_one pos).mp hi
  constructor  <;> linarith

end LateralGraphBox

theorem LateralHit.isolated_graph_box {K : AnalyticKnot} {a b i x p η : ℝ}
    (G : LateralHit K i x p) (hx : x∈Ioo (0:ℝ) 1)
    (order : a  <  i ∧ i  <  b ∧ b  <  a+1) (hη : 0 < η)
    {U : Set Space} (openU : IsOpen U) (atU : K.curve i∈U) :
    ∃ (B : LateralGraphBox K i) (ρ : ℝ) (hp : 0 < ρ),
      i-η  <  B.l ∧ B.r  <  i+η ∧
      B.closedCylinder ρ⊆U ∧
      (∀ z, ‖B.sourceGraph z‖  <  ρ) ∧
      (∀ s∈Icc a b, s∉Ioo B.l B.r →
        K.curve s∈RegularResolution.cylinderExterior (B.scaledChart ρ hp).symm) := by
  obtain ⟨W,_,_⟩ := G.actual_graph_box hx hη
  let E := K.curve '' (Icc a b \ Ioo W.l W.r)
  have continuousK : Continuous K.curve :=
    continuous_iff_continuousAt.mpr (fun s => (K.analytic s trivial).continuousAt)
  have compactE : IsCompact E :=
    (isCompact_Icc.diff isOpen_Ioo).image continuousK
  have missing : K.curve i∉E := by
    rintro ⟨s,hs,eq⟩
    rcases lt_trichotomy s i with lt|rfl|lt
    · exact (OneHole.Extraction.curve_distinct_short K lt
        (by linarith [hs.1.1,order.2.1,order.2.2])) eq.symm
    · exact hs.2 ⟨W.before,W.after⟩
    · exact (OneHole.Extraction.curve_distinct_short K lt
        (by linarith [hs.1.2,order.1,order.2.2])) eq
  let C := sourceSlabChart W.shear 0 1 (by norm_num)
  have center : C (K.curve i)=(x,0) := by
    have fact := G.germ.self_of_nhds
    have y0 : K.curve i 1=0 := by simpa using! fact.1
    have z0 : K.curve i 2=0 := by simpa using! fact.2
    apply Prod.ext
    · simp [C,sourceSlabChart,G.level,y0]
    · exact Complex.ext y0 z0
  have target : U∩Eᶜ ∈ 𝓝 (C.symm (x,0)) := by
    rw [←center,C.symm_apply_apply]
    exact (openU.inter compactE.isClosed.isOpen_compl).mem_nhds ⟨atU,missing⟩
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp
    (C.symm.continuous.continuousAt.preimage_mem_nhds target)
  let ρ := δ/2
  have rp : 0 < ρ := half_pos dp
  have dsmall : ρ < δ := half_lt_self dp
  have fvalue : W.front i=x := by
    have fact := G.germ.self_of_nhds
    have y0 : K.curve i 1=0 := by simpa using! fact.1
    simp [LateralGraphBox.front,G.level,y0]
  obtain ⟨ε,ep,frontNear⟩ := Metric.mem_nhds_iff.mp
    (W.continuous_front.continuousAt.preimage_mem_nhds
      (fvalue ▸ Metric.ball_mem_nhds x rp))
  rw [fvalue] at frontNear
  obtain ⟨τ,tp,sourceSmall⟩ := G.small_graph_neighborhood rp
  let r := min η (min ε (min τ (min (i-W.l) (W.r-i))))
  have rpos : 0 < r := lt_min hη (lt_min ep (lt_min tp
    (lt_min (sub_pos.mpr W.before) (sub_pos.mpr W.after))))
  have re : r ≤ ε := (min_le_right ..).trans (min_le_left ..)
  have rt : r ≤ τ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have rl : r ≤ i-W.l := (min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..)))
  have rr : r ≤ W.r-i := (min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨B,Bl,Br⟩ := G.actual_graph_box hx rpos
  have same : B.shear=W.shear := B.shear_unique G W
  have sameFront : B.front=W.front := by
    funext s
    simp only [LateralGraphBox.front,same]
  have leftNear : W.front B.l∈ball x ρ := frontNear (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor  <;> linarith [B.before])
  have rightNear : W.front B.r∈ball x ρ := frontNear (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor  <;> linarith [B.after])
  rw [←sameFront,B.front_left] at leftNear
  rw [←sameFront,B.front_right] at rightNear
  have leftBounds := (abs_lt.mp (show |B.L-x| < ρ from leftNear))
  have rightBounds := (abs_lt.mp (show |B.R-x| < ρ from rightNear))
  have contained : B.closedCylinder ρ⊆U∩Eᶜ := by
    intro v hv
    have coord := B.closedCylinder_longitudinal hv
    have normal := hv.2
    have nearC : C v∈ball (x,0) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · simp only [C,sourceSlabChart,Real.dist_eq,sub_zero,div_one]
        change |(v 0+W.shear*v 1)-x| < δ
        rw [←same]
        rw [abs_lt]
        constructor  <;> linarith [coord.1,coord.2]
      · change dist (⟨v 1,v 2⟩ : ℂ) 0 < δ
        rw [dist_zero_right]
        exact normal.trans_lt dsmall
    have h := near nearC
    simpa only [mem_preimage,C.symm_apply_apply] using! h
  refine ⟨B,ρ,rp,?_,?_,fun v hv => (contained hv).1,?_,?_⟩
  · linarith [min_le_left η (min ε (min τ (min (i-W.l) (W.r-i))))]
  · linarith [min_le_left η (min ε (min τ (min (i-W.l) (W.r-i))))]
  · exact sourceSmall B (by linarith) (by linarith)
  intro s hs off
  by_cases outside : s∉Ioo W.l W.r
  · apply B.cylinder_outside_of_not_mem rp
    intro hit
    exact (contained hit).2 ⟨s,⟨hs,outside⟩,rfl⟩
  · have inside : s∈Ioo W.l W.r := not_not.mp outside
    have wl : W.l  <  B.l := by linarith
    have wr : B.r  <  W.r := by linarith
    have WBl : B.l∈Icc W.l W.r := ⟨wl.le,by linarith [B.before,W.after]⟩
    have WBr : B.r∈Icc W.l W.r := ⟨by linarith [W.before,B.after],wr.le⟩
    rw [B.scaled_cylinder_exterior rp]
    rcases not_and_or.mp off with low|high
    · left
      have le : s ≤ B.l := le_of_not_gt low
      have orderf := W.front_strictMono.monotoneOn (Ioo_subset_Icc_self inside) WBl le
      rw [←sameFront,B.front_left] at orderf
      change (B.front s-B.L)/(B.R-B.L) ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr orderf) (sub_nonneg.mpr B.gap.le)
    · right; left
      have le : B.r ≤ s := le_of_not_gt high
      have orderf := W.front_strictMono.monotoneOn WBr (Ioo_subset_Icc_self inside) le
      rw [←sameFront,B.front_right] at orderf
      change 1 ≤ (B.front s-B.L)/(B.R-B.L)
      apply (le_div_iff₀ (sub_pos.mpr B.gap)).mpr
      linarith

end
end Trefoil.Cone
