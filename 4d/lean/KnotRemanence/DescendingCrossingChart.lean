module

public import KnotRemanence.DescendingGraphOrder
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
noncomputable section

/-- Equal ordered tangent signs at a transverse crossing force the
same vertical order on both sides in graph coordinates. -/
theorem crossing_graph_order_near {x₀ : ℝ} {f g : Fin 2 → ℝ → ℝ} {a b : Fin 2 → ℝ}
    (hf : ∀ i, HasDerivAt (f i) (a i) x₀) (hg : ∀ i, HasDerivAt (g i) (b i) x₀)
    (hF : f 0 x₀ = f 1 x₀) (hG : g 0 x₀ = g 1 x₀)
    (hsgn : 0 < (a 1-a 0)*(b 1-b 0)) :
    ∀ᶠ x in 𝓝 x₀, ∀ i k, f i x ≤ f k x ↔ g i x ≤ g k x := by
  let F (x : ℝ) := f 1 x-f 0 x
  let G (x : ℝ) := g 1 x-g 0 x
  have h₁ : HasDerivAt F (a 1-a 0) x₀ := (hf 1).sub (hf 0)
  have h₂ : HasDerivAt G (b 1-b 0) x₀ := (hg 1).sub (hg 0)
  have hh := (h₁.tendsto_slope.mul h₂.tendsto_slope) (Ioi_mem_nhds hsgn)
  rw [Filter.mem_map,nhdsWithin,Filter.mem_inf_principal] at hh
  filter_upwards [hh] with x hx
  by_cases he : x = x₀
  · subst x
    intro i k
    fin_cases i <;> fin_cases k <;> simp [hF,hG]
  have hn : 0 < slope F x₀ x * slope G x₀ x := hx he
  have hF₀ : F x₀ = 0 := sub_eq_zero.mpr hF.symm
  have hG₀ : G x₀ = 0 := sub_eq_zero.mpr hG.symm
  rw [slope_def_field,slope_def_field,hF₀,hG₀,sub_zero,sub_zero,div_mul_div_comm] at hn
  have hprod := (div_pos_iff_of_pos_right (mul_self_pos.mpr (sub_ne_zero.mpr he))).mp hn
  change 0 < (f 1 x-f 0 x)*(g 1 x-g 0 x) at hprod
  have orders : (f 0 x ≤ f 1 x ↔ g 0 x ≤ g 1 x) ∧
      (f 1 x ≤ f 0 x ↔ g 1 x ≤ g 0 x) := by
    rcases mul_pos_iff.mp hprod with h|h
    · exact ⟨iff_of_true (sub_pos.mp h.1).le (sub_pos.mp h.2).le,
        iff_of_false (not_le.mpr (sub_pos.mp h.1)) (not_le.mpr (sub_pos.mp h.2))⟩
    · exact ⟨iff_of_false (not_le.mpr (sub_neg.mp h.1)) (not_le.mpr (sub_neg.mp h.2)),
        iff_of_true (sub_neg.mp h.1).le (sub_neg.mp h.2).le⟩
  intro i k
  fin_cases i <;> fin_cases k <;> first
    | exact orders.1
    | exact orders.2
    | exact iff_of_true le_rfl le_rfl

/-- Local chart construction for differentiable transverse graph germs.
The two diagrams need only agree in crossing orientation. -/
theorem transverse_graph_crossing_alignment {x₀ : ℝ} (f g : Fin 2 → ℝ → ℝ) (a b : Fin 2 → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hdf : ∀ i, HasDerivAt (f i) (a i) x₀) (hdg : ∀ i, HasDerivAt (g i) (b i) x₀)
    (hF : f 0 x₀ = f 1 x₀) (hG : g 0 x₀ = g 1 x₀)
    (hsgn : 0 < (a 1-a 0)*(b 1-b 0)) :
    ∃ l r : ℝ, l < x₀ ∧ x₀ < r ∧ ∃ H : AmbientIsotopy ProjectionPlane,
      (∀ t p, (H.homeomorph t p).1 = p.1) ∧
      ∀ i x, x ∈ Icc l r → H.homeomorph 1 (x,f i x) = (x,g i x) := by
  obtain ⟨l,r,_,hnh,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (crossing_graph_order_near hdf hdg hF hG hsgn)
  obtain ⟨hl,hr⟩ := Icc_mem_nhds_iff.mp hnh
  let c (x : ℝ) := max l (min r x)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hmem (x : ℝ) : c x ∈ Icc l r :=
    ⟨le_max_left _ _,max_le (hl.trans hr).le (min_le_left _ _)⟩
  obtain ⟨H,hX,he⟩ := fiberwise_graph_alignment (fun i => f i ∘ c) (fun i => g i ∘ c)
    (fun i => (hf i).comp hc) (fun i => (hg i).comp hc) (fun x => hsub (hmem x))
  refine ⟨l,r,hl,hr,H,hX,fun i x hx => ?_⟩
  simpa only [Function.comp_apply,c,min_eq_right hx.2,max_eq_right hx.1] using he i x

end
end KnotRemanence
