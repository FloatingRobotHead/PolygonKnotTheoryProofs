import TrexagonCompat
import SourceArcReparameterization
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem strict_regular_pair_bound {f : ℝ → Space} {v : Space} {x : ℝ}
    (hd : HasStrictDerivAt f v x) (nonzero : v≠0) :
    ∃ C>0, ∀ᶠ p : ℝ × ℝ in 𝓝 (x,x),
      dist p.1 p.2≤C*dist (f p.1) (f p.2) := by
  have vp : 0<‖v‖ := norm_pos_iff.mpr nonzero
  refine ⟨2/‖v‖,div_pos (by norm_num) vp,?_⟩
  have small := hd.hasStrictFDerivAt.isLittleO.bound (half_pos vp)
  filter_upwards [small] with p hp
  have remainder : ‖f p.1-f p.2-(p.1-p.2) • v‖≤(‖v‖/2)*|p.1-p.2| := by
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,
      Real.norm_eq_abs,ContinuousLinearMap.toSpanSingleton_apply] using! hp
  have triangle := norm_sub_le (f p.1-f p.2)
    (f p.1-f p.2-(p.1-p.2) • v)
  have cancel : (f p.1-f p.2)-(f p.1-f p.2-(p.1-p.2) • v)=(p.1-p.2) • v := by abel
  rw [cancel,norm_smul,Real.norm_eq_abs] at triangle
  rw [Real.dist_eq,dist_eq_norm]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ vp).mpr
  have bound : |p.1-p.2| * ‖v‖≤2*‖f p.1-f p.2‖ := by linarith
  exact bound

theorem regular_compact_arc_inverse_bound {f : ℝ → Space}
    (smooth : ContDiff ℝ 1 f) (regular : ∀x∈Icc (0:ℝ) 1,deriv f x≠0)
    (injective : InjOn f (Icc (0:ℝ) 1)) :
    ∃ C>0, ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      dist s t≤C*dist (f s) (f t) := by
  classical
  let W : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have localBound : ∀z∈W,∃ C>0,∀ᶠ p : ℝ × ℝ in 𝓝 z,
      dist p.1 p.2≤C*dist (f p.1) (f p.2) := by
    intro z hz
    by_cases same : z.1=z.2
    · obtain ⟨C,Cp,near⟩ := strict_regular_pair_bound
        (smooth.hasStrictDerivAt (x:=z.1) (by norm_num)) (regular z.1 hz.1)
      refine ⟨C,Cp,?_⟩
      have pair : (z.1,z.1)=z := Prod.ext rfl same
      simpa only [pair] using! near
    · have dp : 0<dist (f z.1) (f z.2) := dist_pos.mpr
        (fun eq => same (injective hz.1 hz.2 eq))
      let C := 2*(dist z.1 z.2+1)/dist (f z.1) (f z.2)
      have Cp : 0<C := by dsimp [C];positivity
      have top : ∀ᶠp : ℝ × ℝ in 𝓝 z,dist p.1 p.2<dist z.1 z.2+1 :=
        (continuous_fst.dist continuous_snd).continuousAt.eventually_lt_const (by linarith)
      have bottom : ∀ᶠp : ℝ × ℝ in 𝓝 z,
          dist (f z.1) (f z.2)/2<dist (f p.1) (f p.2) :=
        ((smooth.continuous.comp continuous_fst).dist
          (smooth.continuous.comp continuous_snd)).continuousAt.eventually_const_lt (half_lt_self dp)
      refine ⟨C,Cp,?_⟩
      filter_upwards [top,bottom] with p hp hq
      calc
        dist p.1 p.2≤dist z.1 z.2+1 := hp.le
        _ = C*(dist (f z.1) (f z.2)/2) := by dsimp [C];field_simp
        _ ≤ C*dist (f p.1) (f p.2) := mul_le_mul_of_nonneg_left hq.le Cp.le
  choose C Cp near using localBound
  obtain ⟨F,cover⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover'
    (fun z hz => {p : ℝ × ℝ | dist p.1 p.2≤C z hz*dist (f p.1) (f p.2)}) near
  let B : ℝ := 1+∑ z∈F,C z z.property
  have sum_nonneg : 0≤∑z∈F,C z z.property := Finset.sum_nonneg (fun z hz => (Cp z z.property).le)
  refine ⟨B,by dsimp [B];linarith,?_⟩
  intro s hs t ht
  obtain ⟨z,hz,inside⟩ := mem_iUnion₂.mp (cover (show (s,t)∈W from ⟨hs,ht⟩))
  have leSum : C z z.property≤∑z∈F,C z z.property :=
    Finset.single_le_sum (fun (w : W) hw => (Cp w w.property).le) hz
  exact inside.trans (mul_le_mul_of_nonneg_right (by dsimp [B];linarith) dist_nonneg)

theorem source_arc_inverse_bound (K : AnalyticKnot) {a b : ℝ}
    (ordered : a<b) (short : b<a+1) :
    ∃ C>0, ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      dist s t≤C*dist (OneHole.Extraction.sourceArcAt K (a,b) s)
        (OneHole.Extraction.sourceArcAt K (a,b) t) := by
  classical
  open OneHole.Extraction in
  have smooth : ContDiff ℝ 1 (sourceArcAt K (a,b)) := by
    have kc := K.analytic.contDiff (n:=1)
    have param : ContDiff ℝ 1 (fun u : ℝ => (1-u)*a+u*b) := by fun_prop
    exact kc.comp param
  apply regular_compact_arc_inverse_bound smooth
  · intro u hu
    rw [(OneHole.Extraction.sourceArcAt_hasDerivAt K (a,b) u).deriv]
    exact smul_ne_zero (sub_ne_zero.mpr ordered.ne') (K.regular _)
  · intro s hs t ht equal
    have interval (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : (1-u)*a+u*b∈Icc a b := by
      constructor
      · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr ordered.le)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ordered.le)]
    have inj : InjOn K.curve (Icc a b) := by
      intro x hx y hy eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with less|greater
      · exact OneHole.Extraction.curve_distinct_short K less (by linarith [hx.1,hy.2]) eq.symm
      · exact OneHole.Extraction.curve_distinct_short K greater (by linarith [hy.1,hx.2]) eq
    have timeEq := inj (interval s hs) (interval t ht) equal
    have product : (s-t)*(b-a)=0 := by nlinarith [timeEq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr ordered.ne'))

end
end Trefoil.GraphMotion
