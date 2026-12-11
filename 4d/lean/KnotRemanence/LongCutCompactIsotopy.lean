module

public import KnotRemanence.LongCutAmbient

@[expose] public section
namespace KnotRemanence
open Set Filter Topology OnePoint
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Joint continuity of the extension to infinity. A compact set can be
pulled back through all times at once because the inverse motion is jointly
continuous and the time interval is compact. -/
theorem AmbientIsotopy.onePoint_joint (H : AmbientIsotopy X) :
    Continuous (fun p : unitInterval × OnePoint X => (H.homeomorph p.1).onePointCongr p.2) := by
  let F (p : unitInterval × OnePoint X) := (H.homeomorph p.1).onePointCongr p.2
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  cases x using OnePoint.rec with
  | infty =>
    change Tendsto F (𝓝 (t,∞)) (𝓝 (∞ : OnePoint X))
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    intro K hK
    let I (p : unitInterval × X) := (H.homeomorph p.1).symm p.2
    let B := I '' (univ ×ˢ K)
    have hB : IsCompact B := (isCompact_univ.prod hK.2).image H.continuous_symm
    have hn : ((↑) : X → OnePoint X) '' Bᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint X) :=
      OnePoint.hasBasis_nhds_infty.mem_iff.mpr ⟨B,⟨hB.isClosed,hB⟩,Subset.rfl⟩
    have htail := (continuous_snd.tendsto (t,(∞ : OnePoint X))).eventually hn
    filter_upwards [htail] with p hp
    rcases hp with ⟨q,hq,hq'⟩ | hq
    · have hpq : p.2 = (q : OnePoint X) := hq'.symm
      have hnot : H.homeomorph p.1 q ∉ K := by
        intro h
        apply hq
        exact ⟨(p.1,H.homeomorph p.1 q),⟨mem_univ _,h⟩,(H.homeomorph p.1).symm_apply_apply q⟩
      exact Or.inl ⟨H.homeomorph p.1 q,hnot,by simp [F,hpq]⟩
    · exact Or.inr (by simp [F,show p.2 = (∞ : OnePoint X) from hq])
  | coe x =>
    let g : unitInterval × X → unitInterval × OnePoint X :=
      Prod.map id ((↑) : X → OnePoint X)
    have he : IsOpenEmbedding g := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    change ContinuousAt F (g (t,x))
    rw [← he.continuousAt_iff]
    exact (OnePoint.continuous_coe.comp H.continuous).continuousAt

/-- Extend an ambient isotopy by fixing infinity at every time. -/
def AmbientIsotopy.onePoint (H : AmbientIsotopy X) : AmbientIsotopy (OnePoint X) where
  homeomorph t := (H.homeomorph t).onePointCongr
  continuous := H.onePoint_joint
  continuous_symm := H.symm.onePoint_joint
  start := by
    rw [H.start]
    apply Homeomorph.ext
    intro x
    cases x using OnePoint.rec <;> rfl

def cutTranslation (v : PullSpace) : AmbientIsotopy PullSpace where
  homeomorph t := Homeomorph.addRight ((t:ℝ) • v)
  continuous := continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  continuous_symm := continuous_snd.sub ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  start := by
    apply Homeomorph.ext
    intro p
    change p + (0:ℝ) • v = p
    simp

end
end KnotRemanence
