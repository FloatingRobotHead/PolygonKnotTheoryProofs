import TrexagonCompat
import TrexagonDirectSlabSwitch
import Trefoil.Statement

namespace Trefoil.DirectSlab
open Set
noncomputable section

theorem ambient_switch_in_chart {l r : ℝ} (lr : l≤r)
    (chart : Space ≃ₜ Cylinder) (p z₀ z₁ : C(Icc l r,ℂ))
    (nz₀ : ∀ v, z₀ v ≠ p v) (nz₁ : ∀ v, z₁ v ≠ p v)
    (left : z₀ ⟨l,le_rfl,lr⟩ = z₁ ⟨l,le_rfl,lr⟩)
    (right : z₀ ⟨r,lr,le_rfl⟩ = z₁ ⟨r,lr,le_rfl⟩)
    (outside : Set Cylinder) (out : ∀ x∈outside, x.1 ∉ Ioo l r)
    {S T : Set Space}
    (trace₀ : chart '' S = outside ∪ strand p ∪ strand z₀)
    (trace₁ : chart '' T = outside ∪ strand p ∪ strand z₁) :
    AmbientIsotopic S T := by
  obtain ⟨H,cf,ci,starts,_,_,maps⟩ := switch_graphs lr p z₀ z₁ nz₀ nz₁ left right outside out
  let G (t : Time) := (chart.trans (H t)).trans chart.symm
  have pair : Continuous (fun q : Time × Space => (q.1,chart q.2)) :=
    continuous_fst.prodMk (chart.continuous.comp continuous_snd)
  refine ⟨G,chart.symm.continuous.comp (cf.comp pair),chart.symm.continuous.comp (ci.comp pair),?_,?_⟩
  · intro x
    change chart.symm (H 0 (chart x))=x
    rw [starts,chart.symm_apply_apply]
  · rw [←trace₀,←trace₁] at maps
    calc
      G 1 '' S = chart.symm '' (H 1 '' (chart '' S)) := by
        change (fun x => chart.symm (H 1 (chart x))) '' S = _
        rw [image_image,image_image]
      _ = chart.symm '' (chart '' T) := congrArg (fun V : Set Cylinder => chart.symm '' V) maps
      _ = T := by
        ext y
        constructor
        · rintro ⟨u,⟨x,hx,rfl⟩,rfl⟩
          simpa only [chart.symm_apply_apply] using! hx
        · intro hy
          exact ⟨chart y,⟨y,hy,rfl⟩,chart.symm_apply_apply y⟩

end
end Trefoil.DirectSlab
