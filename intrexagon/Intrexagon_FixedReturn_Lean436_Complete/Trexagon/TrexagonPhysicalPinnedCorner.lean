import TrexagonCompat
import TrexagonPhysicalSlabSwitch
import TrexagonPinnedPhysicalSwitch

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric GraphMetric DirectSlab
open TrexagonTransfer.MarkedBandBall TrexagonTransfer.MarkedBandBall.DirectPin
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ}

theorem later_bump_zero (D : SourceBumps K a t n) {j k : Fin n}
    (order : D.site j < D.site k) {u : ℝ} (early : u ≤ D.site j) : D.bump k u = 0 := by
  have separate : D.site j ∉ ball (D.site k) (D.bump k).rOut := by
    intro overlap
    have ne : j ≠ k := fun eq => order.ne (congrArg D.site eq)
    exact disjoint_left.mp (D.disjoint ne)
      (D.source_room (mem_ball_self (D.bump j).rOut_pos)) (D.source_room overlap)
  apply (D.bump k).zero_of_le_dist
  have radius : (D.bump k).rOut ≤ dist (D.site j) (D.site k) := not_lt.mp separate
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr order.le)] at radius
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (early.trans order.le))]
  linarith

theorem earlier_bump_zero (D : SourceBumps K a t n) {j k : Fin n}
    (order : D.site k < D.site j) {u : ℝ} (late : D.site j ≤ u) : D.bump k u = 0 := by
  have separate : D.site j ∉ ball (D.site k) (D.bump k).rOut := by
    intro overlap
    have ne : j ≠ k := fun eq => order.ne (congrArg D.site eq.symm)
    exact disjoint_left.mp (D.disjoint ne)
      (D.source_room (mem_ball_self (D.bump j).rOut_pos)) (D.source_room overlap)
  apply (D.bump k).zero_of_le_dist
  have radius : (D.bump k).rOut ≤ dist (D.site j) (D.site k) := not_lt.mp separate
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr order.le)] at radius
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (order.le.trans late))]
  linarith

theorem spectator_halfspaces (D : SourceBumps K a t n) (j : Fin n) (b : Fin n → ℝ)
    (H : Space →L[ℝ] ℝ) (offset : ℝ)
    (side : ∀ k, k ≠ j →
      (D.site j < D.site k ∧ 0 ≤ b k * H (D.chart k).normal) ∨
      (D.site k < D.site j ∧ b k * H (D.chart k).normal ≤ 0))
    (early : ∀ u ∈ Icc a (D.site j), H (K.curve u) + offset ≤ 0)
    (late : ∀ u ∈ Icc (D.site j) t, 0 ≤ H (K.curve u) + offset) :
    (∀ u ∈ Icc a (D.site j), H (D.bent (Function.update b j 0) u) + offset ≤ 0) ∧
    (∀ u ∈ Icc (D.site j) t, 0 ≤ H (D.bent (Function.update b j 0) u) + offset) := by
  classical
  let coeff := Function.update b j 0
  have expand (u : ℝ) : H (D.bent coeff u) = H (K.curve u) +
      ∑ k, (coeff k * D.bump k u) * H (D.chart k).normal := by
    simp [bent,map_sum]
  have term (k : Fin n) (ne : k ≠ j) (u : ℝ) :
      (coeff k * D.bump k u) * H (D.chart k).normal =
      (b k * H (D.chart k).normal) * D.bump k u := by
    rw [show coeff k = b k from Function.update_of_ne ne _ _]
    ring
  constructor
  · intro u hu
    have nonpos (k : Fin n) : (coeff k * D.bump k u) * H (D.chart k).normal ≤ 0 := by
      by_cases eq : k = j
      · subst k; simp [coeff]
      · rcases side k eq with later|earlier
        · simp [D.later_bump_zero later.1 hu.2]
        · rw [term k eq]
          exact mul_nonpos_of_nonpos_of_nonneg earlier.2 ((D.bump k).nonneg)
    change H (D.bent coeff u) + offset ≤ 0
    rw [expand]
    linarith [early u hu,Finset.sum_nonpos (s := Finset.univ) (fun k _ => nonpos k)]
  · intro u hu
    have nonneg (k : Fin n) : 0 ≤ (coeff k * D.bump k u) * H (D.chart k).normal := by
      by_cases eq : k = j
      · subst k; simp [coeff]
      · rcases side k eq with later|earlier
        · rw [term k eq]
          exact mul_nonneg later.2 ((D.bump k).nonneg)
        · simp [D.earlier_bump_zero earlier.1 hu.1]
    change 0 ≤ H (D.bent coeff u) + offset
    rw [expand]
    linarith [late u hu,Finset.sum_nonneg (s := Finset.univ) (fun k _ => nonneg k)]

theorem pinned_coefficient_switch (D : SourceBumps K a t n) (j : Fin n) (b : Fin n → ℝ)
    (at' : a < t) (spectators : ∀ k, k ≠ j → b k ≠ 0)
    (old : D.family.regularEdges (t,Function.update b j 0))
    (frame : Space ≃ₜ XYZ) (H X : Space →L[ℝ] ℝ) (offset x₀ : ℝ)
    (hCoord : ∀ p, (frame p).1 = H p + offset)
    (xCoord : ∀ p, (frame p).2.1 = X p + x₀)
    (chord : ∀ v : ℝ, frame (edge (K.curve a) (K.curve t) v) =
      (0,(v-(D.chart j).fraction t,0)))
    (velocity : 0 < H (deriv K.curve (D.site j)))
    (side : ∀ k, k ≠ j →
      (D.site j < D.site k ∧ 0 ≤ b k * H (D.chart k).normal) ∨
      (D.site k < D.site j ∧ b k * H (D.chart k).normal ≤ 0))
    (early : ∀ u ∈ Icc a (D.site j), H (K.curve u)+offset ≤ 0)
    (late : ∀ u ∈ Icc (D.site j) t, 0 ≤ H (K.curve u)+offset) :
    ∀ᶠ d : ℝ in 𝓝 0, d ≠ 0 →
      AmbientIsotopic (D.family.trace (t,Function.update b j d))
        (D.family.trace (t,Function.update b j (-d))) := by
  let raw (s : ℝ) := a+s*(t-a)
  let site := (D.site j-a)/(t-a)
  let c := (D.chart j).fraction t
  let src := D.spectatorArc j b
  let ret := edge (K.curve a) (K.curve t)
  have span := sub_pos.mpr at'
  have increasing : StrictMono raw := by
    intro x y lt
    change a+x*(t-a) < a+y*(t-a)
    linarith [mul_lt_mul_of_pos_right lt span]
  have s0 : raw 0 = a := by simp [raw]
  have s1 : raw 1 = t := by simp [raw]
  have onSite : raw site = D.site j := by
    dsimp [raw,site]
    rw [div_mul_cancel₀ _ span.ne']
    ring
  have atS := (D.chart j).contacts.self_of_nhds
  have srcSite : D.site j ∈ Ioo a t := (D.localizes j (mem_ball_self (D.bump j).rOut_pos)).2
  have cBetween : c ∈ Ioo (0:ℝ) 1 := atS.2.1
  have siteBetween : site ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact increasing.lt_iff_lt.mp (by simpa only [s0,onSite] using! srcSite.1)
    · exact increasing.lt_iff_lt.mp (by simpa only [s1,onSite] using! srcSite.2)
  have Ksite : K.curve (D.site j) = ret c := by
    simpa only [(D.chart j).source_at,(D.chart j).height_at,zero_smul,add_zero] using! atS.2.2.1
  have rawCont : Continuous raw := by dsimp [raw]; fun_prop
  have ballAt : ball (D.site j) (D.bump j).rOut ∈ 𝓝 (raw site) := by
    rw [onSite]; exact ball_mem_nhds _ (D.bump j).rOut_pos
  have agree : src =ᶠ[𝓝 site] (K.curve ∘ raw) := by
    filter_upwards [(rawCont.continuousAt (x := site)).eventually ballAt] with s inBall
    change D.bent (Function.update b j 0) (raw s) = K.curve (raw s)
    rw [D.bent_on (u := raw s) _ inBall]
    simp
  have src0 : src 0 = K.curve a := by change D.bent _ (raw 0) = _; rw [s0,D.bent_at_anchor]
  have src1 : src 1 = K.curve t := by change D.bent _ (raw 1) = _; rw [s1,D.endpoints_fixed.self_of_nhds]
  have siteValue : src site = K.curve (D.site j) := by
    simpa only [Function.comp_apply,onSite] using! agree.self_of_nhds
  have ret0 : ret 0 = K.curve a := by simp [ret,edge]
  have ret1 : ret 1 = K.curve t := by simp [ret,edge]
  have anchor : frame (src 0) = (0,(-c,0)) := by rw [src0,←ret0]; simpa only [zero_sub] using! chord 0
  have terminal : frame (src 1) = (0,(1-c,0)) := by rw [src1,←ret1]; exact chord 1
  have centered : frame (src site) = 0 := by rw [siteValue,Ksite,chord]; simp [c]
  have dRaw : HasDerivAt raw (t-a) site := by
    simpa [raw] using! (((hasDerivAt_id site).mul_const (t-a)).const_add a)
  have dK := ((K.analytic (D.site j) trivial).differentiableAt.hasDerivAt).scomp_of_eq
    site dRaw onSite.symm
  have vel : 0 < H (deriv src site) := by
    rw [agree.deriv_eq,dK.deriv,map_smul,smul_eq_mul]
    exact mul_pos span velocity
  have inj : InjOn src (Icc 0 1) := by
    intro u hu v hv eq
    have emb := old.2.1 false
    have sub : (⟨u,hu⟩ : Time) = ⟨v,hv⟩ := emb eq
    exact congrArg Subtype.val sub
  have meet (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1)
      (eq : frame (src s) = (0,(v-c,0))) : s=site ∧ v=c := by
    have mid : raw s ∈ Ioo a t := ⟨s0 ▸ increasing hs.1,s1 ▸ increasing hs.2⟩
    have physical : src s = ret v := frame.injective (eq.trans (chord v).symm)
    obtain ⟨k,z,sk,vk⟩ := (D.central_meetings _ mid hv).mp physical
    have kj : k = j := by
      by_contra ne
      exact spectators k ne (by simpa only [Function.update_of_ne ne] using! z)
    subst k
    exact ⟨increasing.injective (sk.trans onSite.symm),vk⟩
  obtain ⟨before,after⟩ := D.spectator_halfspaces j b H offset side early late
  have low (s : ℝ) (hs : s ∈ Icc 0 site) : (frame (src s)).1 ≤ 0 := by
    rw [hCoord]
    exact before (raw s) ⟨by simpa only [s0] using! increasing.monotone hs.1,by simpa only [onSite] using! increasing.monotone hs.2⟩
  have high (s : ℝ) (hs : s ∈ Icc site 1) : 0 ≤ (frame (src s)).1 := by
    rw [hCoord]
    exact after (raw s) ⟨by simpa only [onSite] using! increasing.monotone hs.1,by simpa only [s1] using! increasing.monotone hs.2⟩
  have chordEq : (fun v : ℝ => frame.symm (0,(v-c,0))) = ret := by
    funext v
    exact frame.symm_apply_eq.mpr (chord v).symm
  obtain ⟨data⟩ := prepare_physical_switch frame src (D.smooth_spectator j b) inj H X offset x₀
    hCoord xCoord siteBetween.1 siteBetween.2 cBetween.1 cBetween.2 anchor terminal centered vel meet low high
  rw [chordEq] at data
  exact D.physical_switch_of_slab j b at' spectators old data.chart
    (neg_le_self data.width_pos.le) data.sourceWindow data.returnWindow data.siteInside
    (siteValue ▸ data.siteHeight) (ret0 ▸ data.anchorOut) (ret1 ▸ data.terminalOut)
    data.roomOpen data.sourceInside data.linear data.offset data.affine data.positive

end
end Trefoil.OneHole.Extraction.SourceBumps
