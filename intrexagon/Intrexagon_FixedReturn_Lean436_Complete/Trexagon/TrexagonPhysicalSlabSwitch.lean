import TrexagonCompat
import TrexagonDirectPhysicalProfile
import TrexagonNarrowSwitch
import Trefoil.Ambient

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric GraphMetric DirectNarrowing DirectSlab
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ}
variable (D : SourceBumps K a t n) (j : Fin n) (b : Fin n → ℝ)

noncomputable def spectatorArc (s : ℝ) := D.bent (Function.update b j 0) (a+s*(t-a))

theorem smooth_spectator : ContDiff ℝ 1 (D.spectatorArc j b) := by
  let param (s : ℝ) := a+s*(t-a)
  have cp : ContDiff ℝ 1 param := by dsimp [param]; fun_prop
  unfold spectatorArc bent
  apply ContDiff.add ((K.analytic.contDiff (n:=1)).comp cp)
  apply ContDiff.sum
  intro k _
  exact ((contDiff_const.mul ((D.bump k).contDiff.comp cp)).smul contDiff_const)

theorem narrow_trace_as_displacement (Q : ContDiffBump (D.site j)) (d : ℝ)
    (inside : ∀ u, Q u ≠ 0 → u ∈ ball (D.site j) (D.bump j).rOut)
    (plateau : ∀ u, Q u ≠ 0 → D.bump j u = 1) :
    (D.narrowFamily j b Q).trace (0,d) =
      edge (K.curve a) (K.curve t) '' Icc 0 1 ∪
        displaced (D.spectatorArc j b) (D.chart j).normal (fun s => Q (a+s*(t-a))) d '' Icc 0 1 := by
  have source (s : ℝ) : (D.narrowFamily j b Q).arc (0,d) false s =
      displaced (D.spectatorArc j b) (D.chart j).normal (fun s => Q (a+s*(t-a))) d s := by
    let u := a+s*(t-a)
    change D.bent (Function.update b j (0+d*Q u)) u =
      D.bent (Function.update b j 0) u + (d*Q u) • (D.chart j).normal
    by_cases h : Q u = 0
    · simp [h]
    · rw [D.bent_on _ (inside u h),D.bent_on _ (inside u h)]
      simp [plateau u h]
  have ret (s : ℝ) : (D.narrowFamily j b Q).arc (0,d) true s =
      edge (K.curve a) (K.curve t) s := rfl
  ext x
  simp only [TwoArcFamily.trace,mem_iUnion,mem_range,mem_union,mem_image]
  constructor
  · rintro ⟨w,z,eq⟩
    cases w
    · exact Or.inr ⟨z,z.property,(source z).symm.trans eq⟩
    · exact Or.inl ⟨z,z.property,(ret z).symm.trans eq⟩
  · rintro (⟨u,hu,eq⟩|⟨u,hu,eq⟩)
    · exact ⟨true,⟨u,hu⟩,(ret u).trans eq⟩
    · exact ⟨false,⟨u,hu⟩,(source u).trans eq⟩

theorem physical_switch_of_slab (at' : a < t)
    (spectators : ∀ k, k ≠ j → b k ≠ 0)
    (old : D.family.regularEdges (t,Function.update b j 0))
    (chart : Cylinder ≃ₜ Space) {l r : ℝ} (lr : l ≤ r)
    (ws : MonotoneWindow chart (D.spectatorArc j b) l r)
    (wr : MonotoneWindow chart (edge (K.curve a) (K.curve t)) l r)
    (siteInside : (D.site j-a)/(t-a) ∈ Ioo ws.lo ws.hi)
    (siteHeight : height chart (K.curve (D.site j)) ∈ Ioo l r)
    (anchorOut : height chart (K.curve a) ∉ Icc l r)
    (terminalOut : height chart (K.curve t) ∉ Icc l r)
    {O : Set Space} (op : IsOpen O) (room : MapsTo (D.spectatorArc j b) (Icc ws.lo ws.hi) O)
    (L : Space →L[ℝ] ℝ) (offset : ℝ) (affine : ∀ x ∈ O, height chart x = L x + offset)
    (positive : ∀ s ∈ Icc ws.lo ws.hi, 0 < L (deriv (D.spectatorArc j b) s)) :
    ∀ᶠ d : ℝ in 𝓝 0, d ≠ 0 →
      AmbientIsotopic (D.family.trace (t,Function.update b j d))
        (D.family.trace (t,Function.update b j (-d))) := by
  let src := D.spectatorArc j b
  let ret := edge (K.curve a) (K.curve t)
  let raw (s : ℝ) := a+s*(t-a)
  let unit (u : ℝ) := (u-a)/(t-a)
  have span : 0 < t-a := sub_pos.mpr at'
  have left (u : ℝ) : raw (unit u) = u := by
    dsimp [raw,unit]
    rw [div_mul_cancel₀ _ span.ne']
    ring
  have right (s : ℝ) : unit (raw s) = s := by
    dsimp [raw,unit]
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ span.ne']
  have cs := D.smooth_spectator j b
  have cc : Continuous (fun u => height chart (src (unit u))) :=
    (continuous_fst.comp chart.symm.continuous).comp (cs.continuous.comp
      (by dsimp [unit]; fun_prop))
  let W := ball (D.site j) (D.bump j).rOut
  have inW : D.site j ∈ W := mem_ball_self (D.bump j).rOut_pos
  have baseAt (u : ℝ) (hw : u ∈ W) : src (unit u) = K.curve u := by
    change D.bent (Function.update b j 0) (raw (unit u)) = _
    rw [left,D.bent_on _ hw]
    simp
  let safe := W ∩ unit ⁻¹' Ioo ws.lo ws.hi ∩
    (fun u => height chart (src (unit u))) ⁻¹' Ioo l r
  have continuousUnit : Continuous unit := by dsimp [unit]; fun_prop
  have near : safe ∈ 𝓝 (D.site j) := inter_mem
    (inter_mem (ball_mem_nhds _ (D.bump j).rOut_pos)
      (continuousUnit.continuousAt.eventually (isOpen_Ioo.mem_nhds siteInside)))
    (cc.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (by simpa only [baseAt _ inW] using! siteHeight)))
  obtain ⟨Q,supp,plateau⟩ := D.exists_subordinate_profile j near
  let mask (s : ℝ) := Q (raw s)
  let supportWindow := unit '' tsupport (Q : ℝ → ℝ)
  have compact : IsCompact supportWindow := by
    apply IsCompact.image _ continuousUnit
    rw [Q.tsupport_eq]
    exact isCompact_closedBall _ _
  have supportMask : Function.support mask ⊆ supportWindow := by
    intro s hs
    exact ⟨raw s,subset_tsupport _ hs,right s⟩
  have safeMask : supportWindow ⊆ (raw ⁻¹' W) ∩ Ioo ws.lo ws.hi ∩
      (fun s => height chart (src s)) ⁻¹' Ioo l r := by
    rintro _ ⟨u,hu,rfl⟩
    have all := supp hu
    exact ⟨⟨show raw (unit u) ∈ W by rw [left]; exact all.1.1,all.1.2⟩,all.2⟩
  have one : mask (unit (D.site j)) = 1 := by
    dsimp [mask]
    rw [left]
    exact Q.one_of_mem_closedBall (mem_closedBall_self Q.rIn_pos.le)
  have normalChart (s : ℝ) (hw : s ∈ raw ⁻¹' W) (v : ℝ) (_ : v ∈ Icc (0:ℝ) 1)
      (k : ℝ) (hit : src s + k • (D.chart j).normal = ret v) : k = 0 := by
    have base : src s = K.curve (raw s) := by simpa only [right] using! baseAt (raw s) hw
    rw [base] at hit
    have contactData := (D.chart j).contacts.self_of_nhds
    have coeff := (contactData.2.2.2 _ (D.localizes j hw).1 k v hit).2.1
    exact coeff.trans (D.chart j).height_at
  have interior (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
      (avoid0 : s ≠ 0) (avoid1 : s ≠ 1) : s ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hs.1 avoid0.symm,lt_of_le_of_ne hs.2 avoid1⟩
  have raw0 : raw 0 = a := by simp [raw]
  have raw1 : raw 1 = t := by simp [raw]
  have src0 : src 0 = K.curve a := by change D.bent _ (raw 0) = _; rw [raw0,D.bent_at_anchor]
  have src1 : src 1 = K.curve t := by change D.bent _ (raw 1) = _; rw [raw1,D.endpoints_fixed.self_of_nhds]
  have ret0 : ret 0 = K.curve a := by simp [ret,edge]
  have ret1 : ret 1 = K.curve t := by simp [ret,edge]
  have unique (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
      (meet : src s = ret v) (level : height chart (ret v) ∈ Icc l r) : s = unit (D.site j) := by
    have si := interior s hs (by rintro rfl; rw [← meet,src0] at level; exact anchorOut level)
      (by rintro rfl; rw [← meet,src1] at level; exact terminalOut level)
    have vi := interior v hv (by rintro rfl; rw [ret0] at level; exact anchorOut level)
      (by rintro rfl; rw [ret1] at level; exact terminalOut level)
    have mid : raw s ∈ Ioo a t := by
      change a < a+s*(t-a) ∧ a+s*(t-a)<t
      constructor <;> nlinarith [mul_pos si.1 span,mul_pos (sub_pos.mpr si.2) span]
    obtain ⟨k,z,atK,_⟩ := (D.central_meetings _ mid vi).mp meet
    have kj : k = j := by
      by_contra ne
      exact spectators k ne (by simpa only [Function.update_of_ne ne] using! z)
    exact (right s).symm.trans (congrArg unit (atK.trans (congrArg D.site kj)))
  have sm : ContDiff ℝ 1 mask := Q.contDiff.comp (by dsimp [raw]; fun_prop)
  have mapped := narrow_switch_for_mask lr src ret (D.chart j).normal ws wr cs
    (show ContinuousOn ret _ by apply Continuous.continuousOn; change Continuous (fun s : ℝ => (1-s) • K.curve a + s • K.curve t); fun_prop) mask sm compact supportMask safeMask one normalChart unique
    op room L offset affine positive
  have nearOld := D.eventually_narrow_isotopic j b Q at' spectators old
  have negMap : Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using! (show Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 (-0)) from continuous_neg.continuousAt)
  have inside (u : ℝ) (hu : Q u ≠ 0) : u ∈ W := (supp (subset_tsupport Q hu)).1.1
  filter_upwards [mapped,nearOld,negMap.eventually nearOld] with d switched oldPos oldNeg
  intro dn
  apply (oldPos dn).trans
  apply AmbientIsotopic.trans _ (oldNeg (neg_ne_zero.mpr dn)).symm
  rw [D.narrow_trace_as_displacement j b Q d inside plateau,
    D.narrow_trace_as_displacement j b Q (-d) inside plateau]
  exact switched dn

end
end Trefoil.OneHole.Extraction.SourceBumps
