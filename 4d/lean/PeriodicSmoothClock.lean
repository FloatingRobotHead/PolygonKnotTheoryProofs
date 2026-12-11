import SmoothVisitClock
namespace KnotRemanence.Oriented.PullValue.SmoothVisitClock
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- Repeat a smooth reparametrization of the unit interval on every unit
interval. Exact identity germs at both ends preserve all derivatives at the seams. -/
theorem periodize (f : SmoothVisitClock)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), f.map t=t) (h1 : ∀ᶠ t in 𝓝 (1:ℝ), f.map t=t) :
    ∃ e : SmoothVisitClock, (∀ t, e.map (t+1) = e.map t+1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ s in 𝓝 t, e.map s=f.map s := by
  obtain ⟨a,apos,ha⟩ := Metric.eventually_nhds_iff.mp h0
  obtain ⟨b,bpos,hb⟩ := Metric.eventually_nhds_iff.mp h1
  let ε := min 1 (min a b)
  have hp : 0 < ε := lt_min (by norm_num) (lt_min apos bpos)
  have he : ε ≤ 1 := min_le_left ..
  have ea : ε ≤ a := (min_le_right ..).trans (min_le_left ..)
  have eb : ε ≤ b := (min_le_right ..).trans (min_le_right ..)
  let L := fun t : ℝ => t + (f.map (Int.fract t) - Int.fract t)
  have loc (v : ℝ) (hv : v ∈ Ioo (-ε) (1+ε)) : L v = f.map v := by
    rcases lt_or_ge v 0 with neg|pos
    · have hfloor : ⌊v⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hv.1],by norm_num; exact neg⟩
      have hv0 : f.map v=v := ha (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.1])
      have hv1 : f.map (v+1)=v+1 := hb (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.1])
      have hf : Int.fract v=v+1 := by rw [Int.fract,hfloor]; push_cast; ring
      simp [L,hf,hv1,hv0]
    · rcases lt_or_ge v 1 with mid|high
      · simp [L,Int.fract_eq_self.mpr ⟨pos,mid⟩]
      · have hfloor : ⌊v⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simpa using high,by norm_num; linarith [hv.2]⟩
        have hv0 : f.map (v-1)=v-1 := ha (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.2])
        have hv1 : f.map v=v := hb (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.2])
        have hf : Int.fract v=v-1 := by rw [Int.fract,hfloor]; norm_num
        simp [L,hf,hv0,hv1]
  have per (t : ℝ) : L (t+1)=L t+1 := by simp only [L, Int.fract_add_one]; ring
  have local_eq (t : ℝ) : L =ᶠ[𝓝 t] fun s => (⌊t⌋:ℝ) + f.map (s-(⌊t⌋:ℝ)) := by
    have range : t-(⌊t⌋:ℝ) ∈ Ioo (-ε) (1+ε) := by constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
    filter_upwards [(continuous_id.sub continuous_const).continuousAt (Ioo_mem_nhds range.1 range.2)] with s hs
    have hz : L (s-(⌊t⌋:ℝ))=L s-(⌊t⌋:ℝ) := by simp only [L,Int.fract_sub_intCast]; ring
    rw [←loc (s-(⌊t⌋:ℝ)) hs,hz]; ring
  have smooth : ContDiff ℝ ∞ L := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact (contDiff_const.add (f.smooth.comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq (local_eq t)
  have speed (t) : 0 < deriv L t := by
    have ht := ((f.smooth.differentiable (by simp) (t-(⌊t⌋:ℝ))).hasDerivAt).comp t ((hasDerivAt_id t).sub_const (⌊t⌋:ℝ))
    have dt := ((ht.const_add (⌊t⌋:ℝ)).congr_of_eventuallyEq (local_eq t)).deriv
    simpa only [mul_one] using (dt ▸ mul_pos (f.speed _) (show (0:ℝ)<1 by norm_num))
  have onInt (n : ℤ) : L n=n := by simp [L,h0.self_of_nhds]
  have onto : Function.Surjective L := by
    intro y
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show (⌊y⌋:ℝ)≤(⌊y⌋:ℝ)+1 by linarith) smooth.continuous.continuousOn
      (show y ∈ Icc (L (⌊y⌋:ℝ)) (L ((⌊y⌋:ℝ)+1)) by rw [per,onInt]; exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩)
    exact ⟨z,hz⟩
  let e := ((strictMono_of_deriv_pos speed).orderIsoOfSurjective L onto).toHomeomorph
  refine ⟨⟨e,smooth,speed⟩,per,fun t ht => ?_⟩
  filter_upwards [Ioo_mem_nhds (show -ε<t by linarith [ht.1]) (show t<1+ε by linarith [ht.2])] with s hs using loc s hs

#print axioms periodize
end
end KnotRemanence.Oriented.PullValue.SmoothVisitClock
