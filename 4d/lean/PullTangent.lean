import PullDoublePoints
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

private theorem chart_deriv {g : ℝ → Plane} {u : ℝ} {v : Plane} (d : HasDerivAt g v u) :
    deriv ((B.chart : Plane → Plane) ∘ g) u = fderiv ℝ B.chart (g u) v :=
  ((B.smooth.differentiable (by simp) (g u)).hasFDerivAt.comp_hasDerivAt u d).deriv

theorem moved_deriv (ρ u : ℝ) :
    deriv (moved B L ρ) u = fderiv ℝ B.chart (pushed L ρ u,u) (deriv (pushed L ρ) u,1) :=
  chart_deriv B ((pushed_smooth L ρ).differentiable (by simp) u |>.hasDerivAt |>.prodMk (hasDerivAt_id u))

theorem axis_deriv (x : ℝ) : deriv S.curve x = fderiv ℝ B.chart (x,0) (1,0) := by
  let f := fun s : ℝ => (s,(0:ℝ))
  have e : (B.chart : Plane → Plane) ∘ f = S.curve := funext B.axis
  rw [←e]
  exact chart_deriv B ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0:ℝ)))

theorem right_deriv (u : ℝ) : deriv S.curve (E.other+B.k*u) =
    B.k • fderiv ℝ B.chart (E.b,u) (0,1) := by
  let f := fun x : ℝ => (E.b,x)
  have e : (B.chart : Plane → Plane) ∘ f = fun x => S.curve (E.other+B.k*x) := funext B.right
  have d := chart_deriv B (g:=f) ((hasDerivAt_const u E.b).prodMk (hasDerivAt_id u))
  rw [e] at d
  have h : HasDerivAt (fun x : ℝ => E.other+B.k*x) B.k u := by
    simpa using ((hasDerivAt_id u).const_mul B.k).const_add E.other
  have c := (S.smooth.differentiable (by simp) (E.other+B.k*u)).hasDerivAt.scomp u h
  change deriv (fun x => S.curve (E.other+B.k*x)) u = _ at d
  have eq : B.k • deriv S.curve (E.other+B.k*u) = fderiv ℝ B.chart (E.b,u) (0,1) := c.deriv.symm.trans d
  rw [←eq,smul_smul,show B.k*B.k=1 by rcases B.sign with h|h <;> rw [h] <;> norm_num,one_smul]

theorem pulled_deriv_near {ρ u : ℝ} (hu : |u| < 1/2) :
    deriv (pulled B L ρ) (E.remote+u) = deriv (moved B L ρ) u := by
  have near : pulled B L ρ =ᶠ[𝓝 (E.remote+u)] fun x => moved B L ρ (x-E.remote) := by
    have interior : E.remote+u ∈ Ioo (E.remote-1/2) (E.remote+1/2) :=
      ⟨by linarith [(abs_lt.mp hu).1],by linarith [(abs_lt.mp hu).2]⟩
    filter_upwards [Ioo_mem_nhds interior.1 interior.2] with x hx
    have g := pulled_local B L (ρ:=ρ) (u:=x-E.remote) (by linarith [hx.1]) (by linarith [hx.2])
    simpa using g
  rw [near.deriv_eq]
  have d := ((moved_smooth B L ρ).differentiable (by simp) u).hasDerivAt.scomp_of_eq (E.remote+u)
    ((hasDerivAt_id (E.remote+u)).sub_const E.remote) (by simp)
  simpa [Function.comp_def] using d.deriv

theorem pulled_eq_near_stationary {ρ t : ℝ} (hr : 0<ρ) (hs : ρ ≤ 1/4)
    (off : ρ < |clock E.remote t|) : pulled B L ρ =ᶠ[𝓝 t] S.curve := by
  let m := ⌊t-E.remote+1/2⌋
  have coord : t-E.remote-(m:ℝ)=clock E.remote t := by unfold clock Int.fract m; ring
  have co : Continuous (fun s : ℝ => |s-E.remote-(m:ℝ)|) := by fun_prop
  have off' : ρ < |t-E.remote-(m:ℝ)| := coord ▸ off
  have g := pulled_germ B L hr hs t
  change pulled B L ρ =ᶠ[𝓝 t] fun s => moved B L ρ (s-E.remote-(m:ℝ)) at g
  filter_upwards [g,co.continuousAt (Ioi_mem_nhds off')] with s eq os
  change ρ < |s-E.remote-(m:ℝ)| at os
  rw [eq,moved,pushed_off L (t:=s-E.remote-(m:ℝ)) hr os.le,B.left]
  rw [show E.remote+(s-E.remote-(m:ℝ))=s-(m:ℝ) by ring]
  simpa using S.periodic.sub_int_mul_eq (x:=s) m

private theorem det_axis_graph (D : Plane →L[ℝ] Plane) (v : ℝ) :
    pullPlaneDet (D (1,0)) (D (v,1))=pullPlaneDet (D (1,0)) (D (0,1)) := by
  rw [show ((v,1):Plane)=v • (1,0)+(0,1) by ext <;> simp,map_add,map_smul]
  unfold pullPlaneDet
  change _*(v*_+_)-_*(v*_+_)=_
  ring

private theorem det_graph_right (D : Plane →L[ℝ] Plane) (v k : ℝ) :
    pullPlaneDet (D (v,1)) (k • D (0,1)) = v*k*pullPlaneDet (D (1,0)) (D (0,1)) := by
  rw [show ((v,1):Plane)=v • (1,0)+(0,1) by ext <;> simp,map_add,map_smul]
  unfold pullPlaneDet
  change (v*_+_)*(k*_)-(v*_+_)*(k*_)=_
  ring

theorem pivot_transversality {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) :
    pullPlaneDet (deriv (pulled B L ρ) (L.f (1/16))) (deriv (pulled B L ρ) E.remote) =
      jac B.chart (L.f (1/16),0) := by
  have eq : newPair B L ρ (E.remote+0) (L.f (1/16)) :=
    Or.inl ⟨clock_near (by norm_num) (by norm_num),⟨0,by simp⟩⟩
  have p := (newPair_hit B L hr hw eq).2
  have d := pulled_deriv_near B L (ρ:=ρ) (u:=0) (by norm_num)
  rw [add_zero] at d
  rw [(pulled_eq_near_stationary B L hr hs p).deriv_eq,d,moved_deriv,pushed_center,axis_deriv]
  exact det_axis_graph _ _

theorem fresh_transversality {ρ u : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4)
    (root : u= -(ρ/2) ∨ u=ρ/2) :
    pullPlaneDet (deriv (pulled B L ρ) (E.remote+u)) (deriv (pulled B L ρ) (E.other+B.k*u)) =
      deriv (pushed L ρ) u * B.k * jac B.chart (E.b,u) := by
  have bound : |u|<1/2 := by rcases root with rfl|rfl <;> rw [abs_lt] <;> constructor <;> linarith
  have near := clock_near (r:=E.remote) (abs_lt.mp bound).1.le (abs_lt.mp bound).2
  have eq : newPair B L ρ (E.remote+u) (E.other+B.k*u) := Or.inr
    ⟨by rwa [near],⟨0,by rw [near]; simp⟩⟩
  have off := (newPair_hit B L hr hw eq).2
  rw [(pulled_eq_near_stationary B L hr hs off).deriv_eq,pulled_deriv_near B L bound,
    moved_deriv,(pushed_crossings L hr u).mpr root,right_deriv]
  exact det_graph_right _ _ _

end
end KnotRemanence.Oriented.EdgeStrip.Selected
