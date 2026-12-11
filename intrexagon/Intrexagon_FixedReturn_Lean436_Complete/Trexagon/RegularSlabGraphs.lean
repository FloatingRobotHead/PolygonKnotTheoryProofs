import TrexagonCompat
import RegularGraphStability
import RegularFiniteMovies

namespace Trefoil.Cone
open Set
open scoped Topology
noncomputable section

def normalProjection : Space →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2))

@[simp] theorem normalProjection_apply (x : Space) :
    normalProjection x=(⟨x 1,x 2⟩ : ℂ) := rfl

theorem moving_arc_slab_graph
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (P : X → ℝ → Space) {s₀ s₁ L R shear : ℝ}
    (interval : s₀<s₁) (gap : L<R)
    (continuousP : Continuous (fun v : X × Icc s₀ s₁ => P v.1 v.2))
    (mono : ∀ x, StrictMonoOn (fun s => P x s 0+shear*P x s 1) (Icc s₀ s₁))
    (covers : ∀ x, P x s₀ 0+shear*P x s₀ 1≤L ∧ R≤P x s₁ 0+shear*P x s₁ 1) :
    ∃ (parameter : X × Time → Icc s₀ s₁) (p : C(X × Time,ℂ)),
      Continuous parameter ∧
      (∀ x z, (sourceSlabChart shear L R gap).symm (z.val,p (x,z))=P x (parameter (x,z))) ∧
      (∀ x, RegularResolution.graphStrand (sourceSlabChart shear L R gap).symm
        (fun z => p (x,z)) =
        {v | ∃ s∈Icc s₀ s₁, P x s=v ∧ v 0+shear*v 1∈Icc L R}) ∧
      (∀ x, StrictMono (fun z : Time => (parameter (x,z)).val)) := by
  let f (x : X) (s : ℝ) := P x s 0+shear*P x s 1
  have cf : Continuous (fun v : X × Icc s₀ s₁ => f v.1 v.2) := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuousP).add
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp continuousP))
  obtain ⟨parameter,cp,coord,onto,increasing,_,_⟩ :=
    parameterized_slab_inverse f interval gap cf mono covers
  let p : C(X × Time,ℂ) := ⟨fun v => normalProjection (P v.1 (parameter v)),
    normalProjection.continuous.comp (continuousP.comp (continuous_fst.prodMk cp))⟩
  have point (x : X) (z : Time) :
      (sourceSlabChart shear L R gap).symm (z.val,p (x,z))=P x (parameter (x,z)) := by
    apply (sourceSlabChart shear L R gap).injective
    rw [Homeomorph.apply_symm_apply]
    apply Prod.ext
    · change z.val=(f x (parameter (x,z))-L)/(R-L)
      rw [coord]
      field_simp [(sub_pos.mpr gap).ne'] <;> ring
    · rfl
  refine ⟨parameter,p,cp,point,?_,increasing⟩
  intro x
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    change (sourceSlabChart shear L R gap).symm (z.val,p (x,z)) ∈ _
    rw [point]
    refine ⟨parameter (x,z),(parameter (x,z)).property,rfl,?_⟩
    change f x (parameter (x,z))∈Icc L R
    rw [coord]
    constructor <;> nlinarith [z.property.1,z.property.2,gap]
  · rintro ⟨s,hs,eq,inside⟩
    have si : f x s∈Icc L R := by rw [←eq] at inside; exact inside
    obtain ⟨z,hz⟩ := onto x ⟨s,hs⟩ si
    refine ⟨z,?_⟩
    change (sourceSlabChart shear L R gap).symm (z.val,p (x,z))=v
    rw [point,hz]
    exact eq

theorem slab_graph_endpoint
    {X : Type*} (P : X → ℝ → Space) {s₀ s₁ L R shear : ℝ}
    (gap : L<R) (x : X) (z : Time)
    (parameter : X × Time → Icc s₀ s₁) (p : X × Time → ℂ)
    (point : ∀ x z, (sourceSlabChart shear L R gap).symm (z.val,p (x,z))=P x (parameter (x,z)))
    (mono : StrictMonoOn (fun s => P x s 0+shear*P x s 1) (Icc s₀ s₁))
    (s : ℝ) (hs : s∈Icc s₀ s₁)
    (coordinate : P x s 0+shear*P x s 1=L+(R-L)*z.val) :
    (sourceSlabChart shear L R gap).symm (z.val,p (x,z))=P x s := by
  have actual := congrArg (fun v : Space => v 0+shear*v 1) (point x z)
  simp only [sourceSlabChart] at actual
  have coord : P x (parameter (x,z)) 0+shear*P x (parameter (x,z)) 1=L+(R-L)*z.val := by
    convert! actual.symm using 1 <;> simp <;> ring
  have eq : (parameter (x,z)).val=s := mono.injOn (parameter (x,z)).property hs (coord.trans coordinate.symm)
  rw [point,eq]

end
end Trefoil.Cone
