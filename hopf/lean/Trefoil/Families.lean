import TrexagonCompat
import Trefoil.Stability

namespace Trefoil
open Set Cone
open scoped Topology

theorem hexagon_family {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]
    (v : B → Fin 6 → Point) (g : ∀ b, GeneralPosition (v b))
    (cv : Continuous (fun b => toSpace ∘ v b)) (a b : B) :
    AmbientIsotopic (range (polygonMap (toSpace ∘ v a))) (range (polygonMap (toSpace ∘ v b))) := by
  let P (t : B) := range (polygonMap (toSpace ∘ v t))
  let S := {t | AmbientIsotopic (P a) (P t)}
  have locally (t : B) : ∀ᶠ s in 𝓝 t, AmbientIsotopic (P t) (P s) :=
    (cv.continuousAt.eventually (hexagon_stability (g t))).mono (fun _ h => h.2)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (locally t).mono (fun s hs => AmbientIsotopic.trans ht hs)
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (locally t).mono (fun s hs h => ht (AmbientIsotopic.trans h hs.symm))
  have all := (show IsClopen S from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ
    (show S.Nonempty from ⟨a,AmbientIsotopic.refl _⟩)
  exact (show b ∈ S by rw [all]; trivial)

private theorem continuous_toSpace : Continuous toSpace := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [toSpace,Function.comp_def] <;> fun_prop

abbrev Spacing := Ioo (0:ℝ) 2

private theorem continuous_outer₁ : Continuous (fun b : Spacing => toSpace ∘ outer₁ b.val) := by
  apply continuous_pi
  intro i
  apply continuous_toSpace.comp
  have ne (b : Spacing) : 3-b.val ≠ 0 := by linarith [b.property.2]
  fin_cases i <;> simp [outer₁] <;> (repeat' apply And.intro) <;> fun_prop (disch := assumption)

private theorem continuous_outer₂ : Continuous (fun b : Spacing => toSpace ∘ outer₂ b.val) := by
  apply continuous_pi
  intro i
  apply continuous_toSpace.comp
  have ne (b : Spacing) : 3-b.val ≠ 0 := by linarith [b.property.2]
  fin_cases i <;> simp [outer₂] <;> (repeat' apply And.intro) <;> fun_prop (disch := assumption)

private theorem continuous_inner : Continuous (fun b : Spacing => toSpace ∘ inner b.val) := by
  apply continuous_pi
  intro i
  apply continuous_toSpace.comp
  fin_cases i <;> simp [Cone.inner] <;> (repeat' apply And.intro) <;> fun_prop

def SamePolygonType (v w : Fin 6 → Point) : Prop :=
  AmbientIsotopic (range (polygonMap (toSpace ∘ v))) (range (polygonMap (toSpace ∘ w)))

theorem cone_families_at_one {b : ℝ} (hb : b ∈ Ioo 0 2) :
    SamePolygonType (outer₁ b) (outer₁ 1) ∧ SamePolygonType (outer₂ b) (outer₂ 1) ∧
    SamePolygonType (inner b) (inner 1) := by
  let one : Spacing := ⟨1,by constructor <;> norm_num⟩
  letI : PreconnectedSpace Spacing := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact ⟨hexagon_family (fun t : Spacing => outer₁ t.val) (fun t => outer₁_generalPosition t.property)
      continuous_outer₁ ⟨b,hb⟩ one,
    hexagon_family (fun t : Spacing => outer₂ t.val) (fun t => outer₂_generalPosition t.property)
      continuous_outer₂ ⟨b,hb⟩ one,
    hexagon_family (fun t : Spacing => inner t.val) (fun t => inner_generalPosition t.property)
      continuous_inner ⟨b,hb⟩ one⟩

end Trefoil
