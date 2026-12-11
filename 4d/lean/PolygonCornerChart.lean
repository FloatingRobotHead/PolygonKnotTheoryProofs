import SmoothDiagramCorner
import KnotRemanence.PolygonLongCutSigns
/-! Compactly supported rounding in the actual coordinates of two adjacent edges. -/
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section

abbrev Plane := ProjectionPlane

/-- The incoming tangent is the image of (1,0), the outgoing one of (1,1). -/
def place (b u v z : Plane) : Plane :=
  (b.1 + z.1*u.1 + z.2*(v.1-u.1), b.2 + z.1*u.2 + z.2*(v.2-u.2))

def readChart (b u v p : Plane) : Plane :=
  (((p.1-b.1)*(v.2-u.2)-(p.2-b.2)*(v.1-u.1))/pullPlaneDet u v,
   (u.1*(p.2-b.2)-u.2*(p.1-b.1))/pullPlaneDet u v)

def chart (b u v : Plane) (h : pullPlaneDet u v ≠ 0) : Plane ≃ₜ Plane where
  toFun := place b u v
  invFun := readChart b u v
  left_inv z := by
    apply Prod.ext <;> dsimp [readChart,place] <;> field_simp <;> unfold pullPlaneDet <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp [readChart,place] <;> field_simp <;> unfold pullPlaneDet <;> ring
  continuous_toFun := by unfold place; fun_prop
  continuous_invFun := by unfold readChart; fun_prop

def broken (b u v : Plane) (t : ℝ) : Plane :=
  if t ≤ 0 then b + t • u else b + t • v

theorem chart_corner (b u v : Plane) (h : pullPlaneDet u v ≠ 0) (t : ℝ) :
    chart b u v h (t,CornerSmoothing.corner 0 1 t) = broken b u v t := by
  by_cases ht : t ≤ 0
  · apply Prod.ext <;> simp [chart,place,broken,CornerSmoothing.corner,ht]
  · have hn := le_of_lt (lt_of_not_ge ht)
    apply Prod.ext <;> simp [chart,place,broken,CornerSmoothing.corner,ht,hn] <;> ring

/-- Round an arbitrary transverse polygon corner inside any given open neighborhood.
The new parametrization is a smooth immersion and agrees exactly with both old rays
outside a chosen parameter interval. The ambient isotopy fixes the complement for all time. -/
theorem round_in_neighborhood (b u v : Plane) (h : pullPlaneDet u v ≠ 0)
    (O : Set Plane) (ho : O ∈ 𝓝 b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (H : AmbientIsotopy Plane) (f : ℝ → Plane),
      ContDiff ℝ ∞ f ∧ Function.Injective f ∧ (∀ t, deriv f t ≠ 0) ∧
      (∀ t, H.homeomorph 1 (broken b u v t) = f t) ∧
      (∀ t, ε ≤ |t| → f t = broken b u v t) ∧
      ∀ s p, p ∉ O → H.homeomorph s p = p := by
  let e := chart b u v h
  have eb : e (0,0) = b := by ext <;> simp [e,chart,place]
  have neigh : e ⁻¹' O ∈ 𝓝 (0,0) := e.continuous.continuousAt (eb ▸ ho)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp neigh
  let δ := min ε (r/3)
  have dpos : 0 < δ := lt_min hε (by positivity)
  obtain ⟨g,H,sm,inj,rg,out,on,fix⟩ :=
    CornerSmoothing.round_corner_in_box 0 1 δ dpos
  let f := fun t : ℝ => e (t,g t)
  have gf : ContDiff ℝ ∞ g := contDiff_snd.comp sm
  have fs : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun t : ℝ => place b u v (t,g t))
    unfold place
    fun_prop
  have readSmooth : ContDiff ℝ ∞ (readChart b u v) := by unfold readChart; fun_prop
  have back : (fun t => (readChart b u v (f t)).1) = id := by
    funext t
    exact congrArg Prod.fst (e.symm_apply_apply (t,g t))
  refine ⟨H.conjugate e.symm,f,fs,fun _ _ he => inj (e.injective he),?_,?_,?_,?_⟩
  · intro t z
    let R := fun p => (readChart b u v p).1
    have diff : DifferentiableAt ℝ R (f t) :=
      (contDiff_fst.comp readSmooth).differentiable (by simp) _
    have d := diff.hasFDerivAt.comp_hasDerivAt t ((fs.differentiable (by simp) t).hasDerivAt)
    change HasDerivAt (fun s => (readChart b u v (f s)).1) _ t at d
    rw [back,z,map_zero] at d
    simpa using d.deriv
  · intro t
    rw [← chart_corner b u v h t]
    change e (H.homeomorph 1 (e.symm (e _))) = e _
    rw [e.symm_apply_apply,on]
  · intro t ht
    have he := out t ((min_le_left _ _).trans ht)
    change e (t,g t) = _
    rw [he,← chart_corner b u v h t]
  · intro s p hp
    let z := e.symm p
    have fixed : H.homeomorph s z = z := by
      apply fix
      by_contra! both
      have d1 : δ ≤ r/3 := min_le_right _ _
      have inside : z ∈ Metric.ball (0,0) r := by
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
        simp only [sub_zero,max_lt_iff]
        norm_num at both
        constructor <;> linarith [both.1,both.2]
      have mem := sub inside
      exact hp (by simpa [z] using mem)
    change e (H.homeomorph s z) = p
    rw [fixed,e.apply_symm_apply]

end
end KnotRemanence.PolygonRounding
