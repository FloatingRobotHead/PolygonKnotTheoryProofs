import TrexagonCompat
import Trefoil.Statement
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace Trefoil
open Set Filter Topology
open scoped Topology OnePoint
noncomputable section

theorem continuous_compactified_family {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace X] [T2Space X] (H : T → X ≃ₜ X)
    (forward : Continuous (fun p : T × X => H p.1 p.2))
    (backward : Continuous (fun p : T × X => (H p.1).symm p.2)) :
    Continuous (fun p : T × OnePoint X => (H p.1).onePointCongr p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,p⟩
  induction p using OnePoint.rec with
  | infty =>
    change map _ (𝓝 (t,(∞ : OnePoint X))) ≤ 𝓝 (∞ : OnePoint X)
    apply OnePoint.le_nhds_infty.mpr
    intro K _ compactK
    let L := (fun p : T × X => (H p.1).symm p.2) '' (univ ×ˢ K)
    have compactL : IsCompact L := (isCompact_univ.prod compactK).image backward
    have near : ((↑) '' L : Set (OnePoint X))ᶜ ∈ 𝓝 (∞ : OnePoint X) :=
      (OnePoint.isOpen_compl_image_coe.mpr ⟨compactL.isClosed,compactL⟩).mem_nhds
        OnePoint.infty_notMem_image_coe
    change ∀ᶠ q : T × OnePoint X in 𝓝 (t,∞),
      (H q.1).onePointCongr q.2 ∈ ((↑) '' Kᶜ ∪ {∞} : Set (OnePoint X))
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds near] with q hq
    rcases q with ⟨v,q⟩
    induction q using OnePoint.rec with
    | infty => exact .inr rfl
    | coe x =>
      refine .inl ⟨H v x,?_,rfl⟩
      intro member
      exact hq ⟨x,⟨(v,H v x),⟨mem_univ _,member⟩,(H v).symm_apply_apply x⟩,rfl⟩
  | coe x =>
    let f := Prod.map (id : T → T) ((↑) : X → OnePoint X)
    have openF : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    rw [ContinuousAt,show (t,(x : OnePoint X))=f (t,x) from rfl,←openF.map_nhds_eq,
      tendsto_map'_iff]
    exact (OnePoint.continuous_coe.comp forward).continuousAt

theorem IsUnknot.compactified_isotopy {S : Set Space} (unk : IsUnknot S) :
    ∃ H : Time → OnePoint Space ≃ₜ OnePoint Space,
      Continuous (fun p : Time × OnePoint Space => H p.1 p.2) ∧
      Continuous (fun p : Time × OnePoint Space => (H p.1).symm p.2) ∧
      (∀ t, H t ∞=∞) ∧ (∀ x, H 0 x=x) ∧
      H 1 '' (((↑) : Space → OnePoint Space) '' S)=((↑) : Space → OnePoint Space) '' roundCircle := by
  obtain ⟨H,forward,backward,start,finish⟩ := unk
  refine ⟨fun t => (H t).onePointCongr,continuous_compactified_family H forward backward,
    continuous_compactified_family (fun t => (H t).symm) backward forward,fun _ => rfl,?_,?_⟩
  · intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg ((↑) : Space → OnePoint Space) (start x)
  · change (H 1).onePointCongr '' (((↑) : Space → OnePoint Space) '' S)=_
    rw [←finish,image_image,image_image]
    rfl

end
end Trefoil

namespace Trefoil
open Set Metric Topology
open scoped OnePoint
noncomputable section

abbrev AmbientThreeSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private instance fourDim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) :=
  ⟨by simp⟩

def compactificationToSphere (pole : AmbientThreeSphere) : OnePoint Space ≃ₜ AmbientThreeSphere := by
  let chart := stereographic' 3 pole
  have full : chart.symm.source=univ := stereographic'_target pole
  have cover : range chart.symm={pole}ᶜ := by
    rw [←image_univ,←full,chart.symm.image_source_eq_target]
    exact stereographic'_source pole
  exact OnePoint.equivOfIsEmbeddingOfRangeEq pole chart.symm (chart.symm.to_isOpenEmbedding full).isEmbedding cover

@[simp] theorem compactificationToSphere_infty (pole : AmbientThreeSphere) :
    compactificationToSphere pole ∞=pole := rfl

theorem IsUnknot.isotopy_in_three_sphere {S : Set Space} (unk : IsUnknot S) (pole : AmbientThreeSphere) :
    let j := compactificationToSphere pole ∘ ((↑) : Space → OnePoint Space)
    ∃ H : Time → AmbientThreeSphere ≃ₜ AmbientThreeSphere,
      Continuous (fun p : Time × AmbientThreeSphere => H p.1 p.2) ∧
      Continuous (fun p : Time × AmbientThreeSphere => (H p.1).symm p.2) ∧
      (∀ t, H t pole=pole) ∧ (∀ x, H 0 x=x) ∧ H 1 '' (j '' S)=j '' roundCircle := by
  let F := compactificationToSphere pole
  obtain ⟨H,forward,backward,fix,start,finish⟩ := unk.compactified_isotopy
  refine ⟨fun t => (F.symm.trans (H t)).trans F,
    F.continuous.comp (forward.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd))),
    F.continuous.comp (backward.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd))),?_,?_,?_⟩
  · intro t
    change F (H t (F.symm pole))=pole
    have atPole : F.symm pole=∞ := F.injective (F.apply_symm_apply pole)
    rw [atPole,fix]
    rfl
  · intro x
    change F (H 0 (F.symm x))=x
    rw [start,F.apply_symm_apply]
  · change (F.symm.trans (H 1) |>.trans F) '' ((F ∘ ((↑) : Space → OnePoint Space)) '' S)=
      (F ∘ ((↑) : Space → OnePoint Space)) '' roundCircle
    rw [image_comp,image_comp,←finish]
    simp only [image_image,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]

end
end Trefoil
