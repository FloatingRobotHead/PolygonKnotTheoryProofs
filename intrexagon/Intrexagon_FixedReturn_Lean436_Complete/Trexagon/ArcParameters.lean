import TrexagonCompat
import TwoExteriorArcs
import Mathlib.Order.Monotone.Union

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Filter Topology Trefoil Trefoil.Tangle
noncomputable section
local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private noncomputable def axial (p : Space) := (packLinear.symm p).1

private theorem small_prefix {P : Time → Prop} (h : ∀ᶠ t in 𝓝 (0:Time), P t) :
    ∃ d : Time, 0 < d ∧ d < 1 ∧ ∀ t ≤ d, P t := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp h
  let a := min (r/2) (1/2:ℝ)
  have pa : 0 < a := lt_min (half_pos hr) (by norm_num)
  have a1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let d : Time := ⟨a,pa.le,a1.le⟩
  refine ⟨d,pa,a1,fun t ht => inside ?_⟩
  change dist (t:ℝ) 0 < r
  rw [Real.dist_0_eq_abs,abs_of_nonneg t.property.1]
  exact (show (t:ℝ) ≤ a from ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))

private theorem linearize_start (x : Time → Space) (emb : IsEmbedding x) (z : ℂ)
    (germ : ∀ᶠ t in 𝓝 (0:Time), railCoordinate (x t) = z) :
    ∃ (h : Time ≃ₜ Time) (a b : ℝ), h 0=0 ∧ h 1=1 ∧
      (∀ᶠ t in 𝓝 (1:Time), h t=t) ∧
      ∀ᶠ t in 𝓝 (0:Time), x (h t) = packLinear (a + b*t.val,z) := by
  obtain ⟨d,dp,d1,constant⟩ := small_prefix germ
  let k (t : Time) := axial (x t)
  have ck : Continuous k := continuous_fst.comp (packLinear.symm.continuous.comp emb.continuous)
  let f (t : Iic d) := k t
  have inj : Function.Injective f := by
    intro s t eq
    apply Subtype.ext
    apply emb.injective
    apply packLinear.symm.injective
    exact Prod.ext eq ((constant _ s.property).trans (constant _ t.property).symm)
  have nonzero : k d - k 0 ≠ 0 := by
    intro h
    have eq : f ⟨d,show d ≤ d from le_rfl⟩ = f ⟨0,show (0:Time) ≤ d from bot_le⟩ := sub_eq_zero.mp h
    exact dp.ne' (congrArg Subtype.val (inj eq))
  let rate := d.val / (k d - k 0)
  let n (t : Time) := rate * (k (min t d) - k 0) + ((t:ℝ) - (min t d).val)
  have cn : Continuous n := by unfold n; fun_prop
  have low {t : Time} (ht : t ≤ d) : n t = rate*(k t-k 0) := by simp [n,min_eq_left ht,min_eq_left (show t.val ≤ d.val from ht)]
  have high {t : Time} (ht : d ≤ t) : n t = t.val := by
    dsimp [n,rate]
    rw [min_eq_right ht,min_eq_right (show d.val ≤ t.val from ht),div_mul_cancel₀ _ nonzero]
    ring
  have increasing : StrictMono n := by
    apply StrictMonoOn.Iic_union_Ici (a:=d)
    · intro s hs t ht st
      rw [low hs,low ht]
      have kinj : InjOn k (Icc (0:Time) d) := fun a ha b hb eq =>
        congrArg Subtype.val (@inj ⟨a,ha.2⟩ ⟨b,hb.2⟩ eq)
      rcases ContinuousOn.strictMonoOn_of_injOn_Icc' dp.le ck.continuousOn kinj with m|m
      · have dir : k 0 < k d := m ⟨le_rfl,dp.le⟩ ⟨dp.le,le_rfl⟩ dp
        apply mul_lt_mul_of_pos_left _ (div_pos (show 0<d.val from dp) (sub_pos.mpr dir))
        exact sub_lt_sub_right (m ⟨bot_le,hs⟩ ⟨bot_le,ht⟩ st) _
      · have dir : k d < k 0 := m ⟨le_rfl,dp.le⟩ ⟨dp.le,le_rfl⟩ dp
        apply mul_lt_mul_of_neg_left _ (div_neg_of_pos_of_neg (show 0<d.val from dp) (sub_neg.mpr dir))
        exact sub_lt_sub_right (m ⟨bot_le,hs⟩ ⟨bot_le,ht⟩ st) _
    · intro s hs t ht st
      rw [high hs,high ht]
      exact st
  have n0 : n 0 = 0 := by simp [low (t:=0) bot_le]
  have n1 : n 1 = 1 := high le_top
  let g (t : Time) : Time := ⟨n t,by
    constructor
    · rw [←n0]; exact increasing.monotone bot_le
    · rw [←n1]; exact increasing.monotone le_top⟩
  have cg : Continuous g := cn.subtype_mk _
  have sur : Function.Surjective g := by
    intro v
    have inter := (isPreconnected_range cn).ordConnected.out (mem_range_self (f:=n) 0) (mem_range_self (f:=n) 1)
    obtain ⟨t,eq⟩ := inter (show v.val ∈ Icc (n 0) (n 1) by simpa only [n0,n1] using! v.property)
    exact ⟨t,Subtype.ext eq⟩
  let h := (Equiv.ofBijective g ⟨fun s t eq => increasing.injective (congrArg Subtype.val eq),sur⟩).toHomeomorphOfContinuousOpen cg
    ((cg.isClosedEmbedding (fun s t eq => increasing.injective (congrArg Subtype.val eq))).isOpenEmbedding_of_surjective sur).isOpenMap
  have h0 : h 0=0 := Subtype.ext n0
  have h1 : h 1=1 := Subtype.ext n1
  have tail : ∀ᶠ t in 𝓝 (1:Time), h.symm t = t := by
    filter_upwards [lt_mem_nhds d1] with t ht
    exact h.symm_apply_eq.mpr (Subtype.ext (high ht.le).symm)
  have h00 : h.symm 0=0 := h.symm_apply_eq.mpr h0.symm
  have mapped : Tendsto h.symm (𝓝 (0:Time)) (𝓝 0) :=
    by simpa only [h00] using! (h.symm.continuous.tendsto (0:Time))
  refine ⟨h.symm,k 0,(k d-k 0)/d.val,h.symm_apply_eq.mpr h0.symm,
    h.symm_apply_eq.mpr h1.symm,tail,?_⟩
  filter_upwards [mapped (gt_mem_nhds dp)] with t ht
  apply packLinear.symm.injective
  rw [packLinear.symm_apply_apply]
  apply Prod.ext
  · have eq : n (h.symm t)=t.val := congrArg Subtype.val (h.apply_symm_apply t)
    rw [low ht.le] at eq
    change k (h.symm t) = _
    change k (h.symm t) = k 0 + (k d-k 0)/d.val * t.val
    rw [←eq]
    dsimp [rate]
    field_simp [nonzero,ne_of_gt (show 0<d.val from dp)] <;> ring
  · exact constant _ ht.le

theorem linear_end_parameters (x : Time → Space) (ex : IsEmbedding x)
    (start : ∀ᶠ t in 𝓝 (0:Time), railCoordinate (x t) = 1)
    (finish : ∀ᶠ t in 𝓝 (1:Time), railCoordinate (x t) = 0) :
    ∃ (h : Time ≃ₜ Time) (a b c d : ℝ), h 0 = 0 ∧ h 1 = 1 ∧
      (∀ᶠ t in 𝓝 (0:Time), x (h t) = packLinear (a+b*t.val,1)) ∧
      (∀ᶠ t in 𝓝 (1:Time), x (h t) = packLinear (c+d*t.val,0)) := by
  obtain ⟨h,a,b,h0,h1,tail,first⟩ := linearize_start x ex 1 start
  let R := unitInterval.symmHomeomorph
  have r0 : R 0 = 1 := unitInterval.symm_zero
  have r1 : R 1 = 0 := unitInterval.symm_one
  have rr (t : Time) : R (R t) = t := unitInterval.symm_symm t
  have toOne : Tendsto R (𝓝 (0:Time)) (𝓝 1) := by simpa only [r0] using! R.continuous.tendsto 0
  have toZero : Tendsto R (𝓝 (1:Time)) (𝓝 0) := by simpa only [r1] using! R.continuous.tendsto 1
  let y := x ∘ h ∘ R
  have ey : IsEmbedding y := ex.comp (h.isEmbedding.comp R.isEmbedding)
  have zero : ∀ᶠ t in 𝓝 (0:Time), railCoordinate (y t)=0 := by
    filter_upwards [toOne tail,toOne finish] with t ht hu
    change h (R t) = R t at ht
    change railCoordinate (x (h (R t))) = 0
    rw [ht]
    exact hu
  obtain ⟨g,c,d,g0,g1,keep,last⟩ := linearize_start y ey 0 zero
  let H := ((R.trans g).trans R).trans h
  refine ⟨H,a,b,c+d,-d,?_,?_,?_,?_⟩
  · simp only [H,Homeomorph.trans_apply,r0,g1,r1,h0]
  · simp only [H,Homeomorph.trans_apply,r1,g0,r0,h1]
  · filter_upwards [toOne keep,first] with t ht hu
    change g (R t)=R t at ht
    simpa only [H,Homeomorph.trans_apply,ht,rr] using! hu
  · filter_upwards [toZero last] with t ht
    change x (h (R (g (R t)))) = _
    change x (h (R (g (R t)))) = packLinear (c+d*(R t).val,0) at ht
    rw [ht]
    congr 2
    change c+d*(1-t.val) = c+d+ -d*t.val
    ring

end
end TrexagonTransfer.PlanarBand.Direct
