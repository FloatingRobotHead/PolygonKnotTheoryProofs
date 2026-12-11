import TrexagonCompat
import NondevelopableTraceIsolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Trefoil.Nondevelopable
open Set Filter Metric
open scoped Topology
noncomputable section

theorem source_longitudinal_positive (x y : ℝ → ℝ) {j l : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y)
    (dyj : deriv y j=l) (ln : l≠0) :
    ∃ R : ℝ, 0<R ∧
      (∀ s∈ball j R, 0<deriv (fun u => x u+((1-deriv x j)/l)*y u) s) ∧
      StrictMonoOn (fun u => x u+((1-deriv x j)/l)*y u) (ball j R) := by
  let m := (1-deriv x j)/l
  let T := fun u => x u+m*y u
  have smooth : ContDiff ℝ 1 T := cx.add (contDiff_const.mul cy)
  have derivative : HasDerivAt T 1 j := by
    have dx := (cx.contDiffAt.hasStrictDerivAt_deriv (x:=j) (by norm_num)).hasDerivAt
    have dy := (cy.contDiffAt.hasStrictDerivAt_deriv (x:=j) (by norm_num)).hasDerivAt
    convert! dx.add (dy.const_mul m) using 1
    rw [dyj]
    dsimp [m]
    field_simp <;> ring
  have atPoint : deriv T j∈Ioi (0:ℝ) := by
    change (0:ℝ)<deriv T j
    rw [derivative.deriv]
    norm_num
  have near := (smooth.continuous_deriv le_rfl).continuousAt.eventually
    (isOpen_Ioi.mem_nhds atPoint)
  obtain ⟨R,pos,bound⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨R,pos,bound,?_⟩
  exact strictMonoOn_of_deriv_pos (convex_ball j R) smooth.continuous.continuousOn
    (fun s hs => bound (interior_subset hs))

theorem source_station_order {T : ℝ → ℝ} {V : Set ℝ} {j p r : ℝ}
    (mono : StrictMonoOn T V) (jV : j∈V) (center : T j=p) (rp : 0<r)
    (source : C(Time,ℝ)) (inside : ∀ v, source v∈V)
    (station : ∀ v, T (source v)=p+r*(2*(v:ℝ)-1)) :
    StrictMono source ∧ source 0<j ∧ j<source 1 := by
  have image_mono : StrictMono (fun v => T (source v)) := by
    intro u v lt
    change T (source u)<T (source v)
    rw [station,station]
    have uv : (u:ℝ)<v := lt
    nlinarith
  have sm : StrictMono source := by
    intro u v uv
    apply lt_of_not_ge
    intro reverse
    exact (not_le_of_gt (image_mono uv))
      (mono.monotoneOn (inside v) (inside u) reverse)
  refine ⟨sm,?_,?_⟩
  · apply lt_of_not_ge
    intro reverse
    have h := mono.monotoneOn jV (inside 0) reverse
    rw [center,station] at h
    norm_num at h
    linarith
  · apply lt_of_not_ge
    intro reverse
    have h := mono.monotoneOn (inside 1) jV reverse
    rw [center,station] at h
    norm_num at h
    linarith

theorem monotone_source_range (source : C(Time,ℝ)) (mono : StrictMono source) :
    range source=Icc (source 0) (source 1) := by
  apply Subset.antisymm
  · rintro s ⟨v,rfl⟩
    exact ⟨mono.monotone (show (0:Time)≤v from v.property.1),
      mono.monotone (show v≤(1:Time) from v.property.2)⟩
  · have connected : OrdConnected (range source) :=
      (isPreconnected_range source.continuous).ordConnected
    exact connected.out (mem_range_self 0) (mem_range_self 1)

theorem source_sections_equal {T : ℝ → ℝ} {V : Set ℝ} (inj : InjOn T V)
    (s u : C(Time,ℝ)) (si : ∀ v, s v∈V) (ui : ∀ v, u v∈V)
    (station : ∀ v, T (s v)=T (u v)) : s=u := by
  ext v
  exact inj (si v) (ui v) (station v)

end
end Trefoil.Nondevelopable
