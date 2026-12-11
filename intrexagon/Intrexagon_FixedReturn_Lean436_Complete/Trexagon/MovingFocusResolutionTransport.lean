import TrexagonCompat
import MovingFocusPhysicalTransport
import MovingFocusCrossingSigns

namespace Trefoil.MovingFocus
open Set

noncomputable def slabExterior (lo hi : ℝ) : Set HeightSpace :=
  {x | x.1 ∉ Ioo lo hi ∨ 1 ≤ ‖x.2‖}

noncomputable def strandTrace (lo hi : ℝ) (p : C(Time,ℂ)) : Set HeightSpace :=
  range (fun u : Time => slabPoint lo hi u (p u))

theorem relative_resolution_motion {lo hi : ℝ} (gap : lo < hi)
    (p q P Q : C(Time,ℂ)) (relative : Tangle.Relative p q P Q {0,1}) :
    ∃ M : RelativeSlabMotion lo hi,
      (∀ t u, u ∈ ({0,1} : Set Time) →
        M.map t (slabPoint lo hi u (p u))=slabPoint lo hi u (p u) ∧
        M.map t (slabPoint lo hi u (q u))=slabPoint lo hi u (q u)) ∧
      M.map 1 '' strandTrace lo hi p=strandTrace lo hi P ∧
      M.map 1 '' strandTrace lo hi q=strandTrace lo hi Q := by
  obtain ⟨G,level,start,marks,rim,faces⟩ := relative
  obtain ⟨M,agrees⟩ := extend_closed_height_motion G level start rim
    (fun t x => ⟨faces 0 (by simp) t x,faces 1 (by simp) t x⟩) gap
  refine ⟨M,?_,?_,?_⟩
  · intro t u hu
    constructor
    · rw [agrees,faces u hu t (p u)]
    · rw [agrees,faces u hu t (q u)]
  · change M.map 1 '' range (fun u => slabPoint lo hi u (p u)) = _
    rw [←range_comp]
    apply congrArg Set.range
    funext u
    simp only [Function.comp_apply]
    rw [agrees,(marks u).1]
  · change M.map 1 '' range (fun u => slabPoint lo hi u (q u)) = _
    rw [←range_comp]
    apply congrArg Set.range
    funext u
    simp only [Function.comp_apply]
    rw [agrees,(marks u).2]

theorem relative_resolution_spatial_motion {lo hi : ℝ} (gap : lo < hi)
    (chart : HeightSpace ≃ₜ Space) (p q P Q : C(Time,ℂ))
    (relative : Tangle.Relative p q P Q {0,1}) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun v : Time × Space => H v.1 v.2) ∧
      Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, chart.symm x∈slabExterior lo hi → H t x=x) ∧
      (∀ t u, u∈({0,1} : Set Time) →
        H t (chart (slabPoint lo hi u (p u)))=chart (slabPoint lo hi u (p u)) ∧
        H t (chart (slabPoint lo hi u (q u)))=chart (slabPoint lo hi u (q u))) ∧
      (H 1 '' (chart '' strandTrace lo hi p)=chart '' strandTrace lo hi P) ∧
      (H 1 '' (chart '' strandTrace lo hi q)=chart '' strandTrace lo hi Q) ∧
      ∀ exterior : Set Space,
        exterior ⊆ chart.symm ⁻¹' slabExterior lo hi →
        H 1 '' ((chart '' strandTrace lo hi p) ∪
          (chart '' strandTrace lo hi q) ∪ exterior) =
          (chart '' strandTrace lo hi P) ∪ (chart '' strandTrace lo hi Q) ∪ exterior := by
  obtain ⟨M,ends,first,second⟩ := relative_resolution_motion gap p q P Q relative
  let H (t : Time) : Space ≃ₜ Space := chart.symm.trans ((M.map t).trans chart)
  have evaluation (t : Time) (x : Space) :
      H t x=chart (M.map t (chart.symm x)) := rfl
  have cf : Continuous (fun v : Time × Space => H v.1 v.2) :=
    chart.continuous.comp (M.continuous_map.comp
      (continuous_fst.prodMk (chart.symm.continuous.comp continuous_snd)))
  have ci : Continuous (fun v : Time × Space => (H v.1).symm v.2) :=
    chart.continuous.comp (M.continuous_symm.comp
      (continuous_fst.prodMk (chart.symm.continuous.comp continuous_snd)))
  have fixed (t : Time) (x : Space) (hx : chart.symm x∈slabExterior lo hi) :
      H t x=x := by
    rw [evaluation,M.exterior t (chart.symm x) hx,chart.apply_symm_apply]
  have imageChart (S : Set HeightSpace) :
      H 1 '' (chart '' S)=chart '' (M.map 1 '' S) := by
    rw [image_image,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,evaluation,chart.symm_apply_apply]
  have movesFirst : H 1 '' (chart '' strandTrace lo hi p)=chart '' strandTrace lo hi P := by
    rw [imageChart,first]
  have movesSecond : H 1 '' (chart '' strandTrace lo hi q)=chart '' strandTrace lo hi Q := by
    rw [imageChart,second]
  refine ⟨H,cf,ci,?_,fixed,?_,movesFirst,movesSecond,?_⟩
  · intro x
    rw [evaluation,M.initial,chart.apply_symm_apply]
  · intro t u hu
    constructor
    · rw [evaluation,chart.symm_apply_apply,(ends t u hu).1]
    · rw [evaluation,chart.symm_apply_apply,(ends t u hu).2]
  · intro exterior outside
    have fixImage : H 1 '' exterior=exterior := by
      calc H 1 '' exterior = id '' exterior :=
            image_congr (fun x hx => fixed 1 x (outside hx))
           _ = exterior := image_id exterior
    rw [image_union,image_union,movesFirst,movesSecond,fixImage]

theorem relative_resolution_unknot_iff {lo hi : ℝ} (gap : lo < hi)
    (chart : HeightSpace ≃ₜ Space) (p q P Q : C(Time,ℂ))
    (relative : Tangle.Relative p q P Q {0,1})
    {S T exterior : Set Space}
    (outside : exterior ⊆ chart.symm ⁻¹' slabExterior lo hi)
    (source : S=(chart '' strandTrace lo hi p) ∪
      (chart '' strandTrace lo hi q) ∪ exterior)
    (target : T=(chart '' strandTrace lo hi P) ∪
      (chart '' strandTrace lo hi Q) ∪ exterior) :
    AmbientIsotopic S T ∧ (IsUnknot S ↔ IsUnknot T) := by
  obtain ⟨H,cf,ci,start,_,_,_,_,moves⟩ :=
    relative_resolution_spatial_motion gap chart p q P Q relative
  have isotopy : AmbientIsotopic S T :=
    ⟨H,cf,ci,start,by rw [source,target]; exact moves exterior outside⟩
  exact ⟨isotopy,⟨fun unknotted => isotopy.symm.trans unknotted,
    fun unknotted => isotopy.trans unknotted⟩⟩

end Trefoil.MovingFocus
