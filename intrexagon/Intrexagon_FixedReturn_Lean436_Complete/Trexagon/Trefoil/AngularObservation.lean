import TrexagonCompat
import Trefoil.Planarity
import Trefoil.AngleSlide

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology

theorem odd_jet_of_nontangent (K : AnalyticKnot) {a b : ℝ} (distinct : K.curve b ≠ K.curve a)
    (nontangent : ¬endpointTangent K a b) : oddRadialJet K a b := by
  classical
  let x := K.curve b-K.curve a
  let v := deriv K.curve b
  obtain ⟨i,I⟩ : ∃ i,x i≠0 := by by_contra! H;exact distinct (by ext i;exact sub_eq_zero.mp (H i))
  obtain ⟨j,J⟩ : ∃ j, x i*v j-x j*v i≠0 := by
    by_contra! H
    have vi : v i≠0 := by
      intro e; apply K.regular b;ext k
      have h := H k;rw [e,mul_zero,sub_zero] at h;exact (mul_eq_zero.mp h).resolve_left I
    apply nontangent;refine ⟨x i/v i,?_⟩
    ext k;change x k = _*v k;field_simp [vi];linarith only [H k]
  let N := x i • EuclideanSpace.proj (𝕜 := ℝ) j - x j • EuclideanSpace.proj i
  let f (s : ℝ) := N (K.curve s-K.curve a)
  have D : deriv f b=N v := (N.hasFDerivAt.comp_hasDerivAt b ((K.analytic b trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  refine ⟨N,1,by decide,order_of_first_derivative_term (f := f) _ ?_ ?_⟩
  · intro k hk;obtain rfl : k=0 := by omega
    change x i*x j-x j*x i=0;ring
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,D] using! J

theorem angular_window (K : AnalyticKnot) {a b : ℝ} (ha : a∈Ico 0 1) (hb : b∈Ioo a (a+1))
    (D : Space →L[ℝ] ℝ) (pos : ∀ s ∈ Ioo a (a+1), 0<D (K.curve s-K.curve a))
    (jet : oddRadialJet K a b) :
    ∃ (N : Space →L[ℝ] ℝ) (l r : ℝ), a<l ∧ l<b ∧ b<r ∧ r<a+1 ∧
      StrictMonoOn (fun s => N (K.curve s-K.curve a)/D (K.curve s-K.curve a)) (Icc l r) := by
  obtain ⟨N,n,odd,order⟩ := jet
  let d (s : ℝ) := D (K.curve s-K.curve a)
  let f (s : ℝ) := N (K.curve s-K.curve a)/d s
  have den : d b≠0 := (pos b hb).ne'
  have A : AnalyticAt ℝ f b := (radial_analytic K a b N).div (radial_analytic K a b D) den
  obtain ⟨g,G,gn,rep⟩ := (radial_analytic K a b N).order_eq_nat_iff.mp order
  obtain ⟨U,nb,inj⟩ := injOn_of_odd_order A odd (A.order_eq_nat_iff.mpr
    ⟨fun s => g s/d s,G.div (radial_analytic K a b D) den,div_ne_zero gn den,by
      filter_upwards [rep] with s h;dsimp [f];rw [h];simp only [smul_eq_mul];ring⟩)
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem nb (isOpen_Ioo.mem_nhds hb))
  let l := b-ρ/2
  let r := b+ρ/2
  have lr : l<r := by dsimp [l,r];linarith
  have W (s) (h : s∈Icc l r) : s∈U ∧ s∈Ioo a (a+1) := by
    apply sub;rw [mem_ball,Real.dist_eq,abs_lt];dsimp [l,r] at h;constructor <;> linarith [h.1,h.2]
  have left := W l (left_mem_Icc.mpr lr.le)
  have right := W r (right_mem_Icc.mpr lr.le)
  have c : ContinuousOn f (Icc l r) := fun t h => ((radial_analytic K a t N).div
    (radial_analytic K a t D) (pos _ (W _ h).2).ne').continuousAt.continuousWithinAt
  have mono := c.strictMonoOn_of_injOn_Icc' lr.le (inj.mono fun _ h => (W _ h).1)
  have mid : l<b ∧ b<r := by dsimp [l,r];constructor <;> linarith
  rcases mono with m|m
  · exact ⟨N,l,r,left.2.1,mid.1,mid.2,right.2.2,m⟩
  · refine ⟨-N,l,r,left.2.1,mid.1,mid.2,right.2.2,?_⟩
    intro s hs t ht st
    change -N (K.curve s-K.curve a) / d s < -N (K.curve t-K.curve a) / d t
    simp only [neg_div];exact neg_lt_neg (m hs ht st)
end Trefoil.Slide
