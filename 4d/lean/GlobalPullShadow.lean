import PeriodicPull
import AnnularChart
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

theorem moved_smooth (ρ : ℝ) : ContDiff ℝ ∞ (moved B L ρ) :=
  B.smooth.comp ((pushed_smooth L ρ).prodMk contDiff_id)

private theorem vector_ne {D : Plane →L[ℝ] Plane}
    (h : pullPlaneDet (D (1,0)) (D (0,1)) ≠ 0) (x : ℝ) : D (x,1) ≠ 0 := by
  have dec : ((x,1):Plane) = x • (1,0) + (0,1) := by ext <;> simp
  rw [dec,map_add,map_smul]
  intro eq
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  change x*(D (1,0)).1+(D (0,1)).1=0 at h1
  change x*(D (1,0)).2+(D (0,1)).2=0 at h2
  apply h
  unfold pullPlaneDet
  linear_combination (D (1,0)).1 * h2 - (D (1,0)).2 * h1

theorem moved_regular {ρ : ℝ} (hr : 0 < ρ) (hw : ρ ≤ B.width) (u : ℝ) : deriv (moved B L ρ) u ≠ 0 := by
  by_cases active : |u| ≤ ρ
  · let p : Plane := (pushed L ρ u,u)
    have dg := (pushed_smooth L ρ).differentiable (by simp) u
    have dg2 : HasDerivAt (fun x => (pushed L ρ x,x)) (deriv (pushed L ρ) u,1) u := dg.hasDerivAt.prodMk (hasDerivAt_id u)
    have d := ((B.smooth.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt (f := fun x => (pushed L ρ x,x)) u dg2
    change deriv ((B.chart : Plane → Plane) ∘ (fun x => (pushed L ρ x,x))) u ≠ 0
    rw [d.deriv]
    exact vector_ne (B.nondegenerate _ (B.inside (in_box B L (active.trans hw)))) _
  · have off : moved B L ρ =ᶠ[𝓝 u] fun x => S.curve (E.remote+x) := by
      filter_upwards [continuous_abs.continuousAt (Ioi_mem_nhds (lt_of_not_ge active))] with x hx
      exact (show _ from by unfold moved; rw [pushed_off L hr hx.le,B.left])
    rw [off.deriv_eq]
    have d := (S.smooth.differentiable (by simp) (E.remote+u)).hasDerivAt.scomp u
      ((hasDerivAt_id u).const_add E.remote)
    have e : deriv (fun x => S.curve (E.remote+x)) u = deriv S.curve (E.remote+u) := by simpa [Function.comp_def] using d.deriv
    rw [e]; exact S.regular _

private def localTime (r t : ℝ) := t-r+1/2

theorem pulled_germ {ρ : ℝ} (hr : 0<ρ) (hs : ρ ≤ 1/4) (t : ℝ) :
    pulled B L ρ =ᶠ[𝓝 t] fun s => moved B L ρ (s-E.remote-(⌊localTime E.remote t⌋:ℝ)) := by
  let q := fun x : ℝ => moved B L ρ (x-1/2)
  let base := fun x : ℝ => S.curve (E.remote+(x-1/2))
  have per : Function.Periodic base 1 := fun x => by
    dsimp [base]; rw [show E.remote+(x+1-1/2)=E.remote+(x-1/2)+1 by ring,S.periodic]
  have agree (x : ℝ) (hx : x ≤ 1/4 ∨ 3/4 ≤ x) : q x=base x := by
    have off : ρ ≤ |x-1/2| := le_abs.mpr (by rcases hx with h|h; exact Or.inr (by linarith); exact Or.inl (by linarith))
    dsimp [q,base,moved]; rw [pushed_off L hr off,B.left]
  have g := (Annular.wrap_local q base per agree (localTime E.remote t)).comp_tendsto
    (show ContinuousAt (localTime E.remote) t from by unfold localTime; fun_prop).tendsto
  filter_upwards [g] with s h
  change moved B L ρ (Int.fract (localTime E.remote s)-1/2) = moved B L ρ _
  change moved B L ρ (Int.fract (localTime E.remote s)-1/2) =
    moved B L ρ (localTime E.remote s-(⌊localTime E.remote t⌋:ℝ)-1/2) at h
  rw [h]
  congr 1
  unfold localTime
  ring

theorem pulled_smooth {ρ : ℝ} (hr : 0<ρ) (hs : ρ ≤ 1/4) : ContDiff ℝ ∞ (pulled B L ρ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact ((moved_smooth B L ρ).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (pulled_germ B L hr hs t)

theorem pulled_regular {ρ : ℝ} (hr : 0<ρ) (hs : ρ ≤ 1/4) (hw : ρ ≤ B.width) (t : ℝ) :
    deriv (pulled B L ρ) t ≠ 0 := by
  rw [(pulled_germ B L hr hs t).deriv_eq]
  let c : ℝ := ⌊localTime E.remote t⌋
  have dt := ((hasDerivAt_id t).sub_const E.remote).sub_const c
  have d := ((moved_smooth B L ρ).differentiable (by simp) (t-E.remote-c)).hasDerivAt.scomp t dt
  change deriv ((moved B L ρ) ∘ (fun s => s-E.remote-c)) t ≠ 0
  have h : deriv ((moved B L ρ) ∘ (fun s => s-E.remote-c)) t = deriv (moved B L ρ) (t-E.remote-c) := by simpa using d.deriv
  rw [h]; exact moved_regular B L hr hw _

end
end KnotRemanence.Oriented.EdgeStrip.Selected
