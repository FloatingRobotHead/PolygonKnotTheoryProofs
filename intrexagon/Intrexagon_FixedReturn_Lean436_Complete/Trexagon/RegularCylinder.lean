import TrexagonCompat
import Trefoil.TangleMotion

namespace Trefoil.RegularResolution
open Set
open scoped Topology

noncomputable section

private def clamp (x : ℝ) : Time :=
  ⟨max 0 (min 1 x), le_max_left ..,
    max_le zero_le_one (min_le_left ..)⟩

private theorem clamp_continuous : Continuous clamp :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clamp_of_time (z : Time) : clamp z.val = z := by
  apply Subtype.ext
  exact (max_eq_right (le_min zero_le_one z.property.1)).trans
    (min_eq_right z.property.2)

private theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  apply Subtype.ext
  exact max_eq_left ((min_le_right 1 x).trans h)

private theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  apply Subtype.ext
  simp [clamp, min_eq_left h]

def cylinderExterior (box : (ℝ × ℂ) ≃ₜ Space) : Set Space :=
  {x | (box.symm x).1 ≤ 0 ∨ 1 ≤ (box.symm x).1 ∨ 1 ≤ ‖(box.symm x).2‖}

def graphStrand (box : (ℝ × ℂ) ≃ₜ Space) (p : Time → ℂ) : Set Space :=
  range (fun z : Time => box (z.val,p z))

theorem extend_cylinder_motion (box : (ℝ × ℂ) ≃ₜ Space)
    (H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ)
    (level : ∀ v, (H v).1 = v.1)
    (start : ∀ z w, H ((0,z),w) = ((0,z),w))
    (rim : ∀ v w, 1 ≤ ‖w‖ → H (v,w) = (v,w))
    (ends : ∀ t z w, z = 0 ∨ z = 1 → H ((t,z),w) = ((t,z),w)) :
    ∃ F : Time → Space ≃ₜ Space,
      Continuous (fun v : Time × Space => F v.1 v.2) ∧
      Continuous (fun v : Time × Space => (F v.1).symm v.2) ∧
      (∀ x, F 0 x = x) ∧
      (∀ t x, x ∈ cylinderExterior box → F t x = x) ∧
      (∀ t z w, F t (box (z.val,w)) = box (z.val,(H ((t,z),w)).2)) := by
  have invLevel (v) : (H.symm v).1 = v.1 := by
    have e := level (H.symm v)
    rw [H.apply_symm_apply] at e
    exact e.symm
  let forward (t : Time) (v : ℝ × ℂ) : ℝ × ℂ :=
    (v.1,(H ((t,clamp v.1),v.2)).2)
  let backward (t : Time) (v : ℝ × ℂ) : ℝ × ℂ :=
    (v.1,(H.symm ((t,clamp v.1),v.2)).2)
  have left (t : Time) (v : ℝ × ℂ) : backward t (forward t v) = v := by
    refine Prod.ext (by rfl) ?_
    have e := congrArg Prod.snd (H.symm_apply_apply ((t,clamp v.1),v.2))
    have pair : ((t,clamp v.1),(H ((t,clamp v.1),v.2)).2) =
        H ((t,clamp v.1),v.2) := by
      apply Prod.ext
      · exact (level ((t,clamp v.1),v.2)).symm
      · rfl
    change (H.symm ((t,clamp v.1),(H ((t,clamp v.1),v.2)).2)).2 = v.2
    rw [pair]
    exact e
  have right (t : Time) (v : ℝ × ℂ) : forward t (backward t v) = v := by
    refine Prod.ext (by rfl) ?_
    have e := congrArg Prod.snd (H.apply_symm_apply ((t,clamp v.1),v.2))
    have pair : ((t,clamp v.1),(H.symm ((t,clamp v.1),v.2)).2) =
        H.symm ((t,clamp v.1),v.2) := by
      apply Prod.ext
      · exact (invLevel ((t,clamp v.1),v.2)).symm
      · rfl
    change (H ((t,clamp v.1),(H.symm ((t,clamp v.1),v.2)).2)).2 = v.2
    rw [pair]
    exact e
  have cf : Continuous (fun v : Time × (ℝ × ℂ) => forward v.1 v.2) := by
    dsimp [forward]
    exact continuous_snd.fst.prodMk
      (H.continuous.comp ((continuous_fst.prodMk
        (clamp_continuous.comp continuous_snd.fst)).prodMk continuous_snd.snd)).snd
  have ci : Continuous (fun v : Time × (ℝ × ℂ) => backward v.1 v.2) := by
    dsimp [backward]
    exact continuous_snd.fst.prodMk
      (H.symm.continuous.comp ((continuous_fst.prodMk
        (clamp_continuous.comp continuous_snd.fst)).prodMk continuous_snd.snd)).snd
  let J (t : Time) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
    { toFun := forward t
      invFun := backward t
      left_inv := left t
      right_inv := right t
      continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  let F (t : Time) := (box.symm.trans (J t)).trans box
  refine ⟨F,box.continuous.comp (cf.comp
    (continuous_fst.prodMk (box.symm.continuous.comp continuous_snd))),
    box.continuous.comp (ci.comp
    (continuous_fst.prodMk (box.symm.continuous.comp continuous_snd))),?_,?_,?_⟩
  · intro x
    change box (forward 0 (box.symm x)) = x
    rw [show forward 0 (box.symm x) = box.symm x by
      refine Prod.ext (by rfl) ?_
      change (H ((0,clamp (box.symm x).1),(box.symm x).2)).2 = (box.symm x).2
      exact congrArg Prod.snd (start (clamp (box.symm x).1) (box.symm x).2)]
    exact box.apply_symm_apply x
  · intro t x hx
    change box (forward t (box.symm x)) = x
    suffices forward t (box.symm x) = box.symm x by
      rw [this,box.apply_symm_apply]
    refine Prod.ext (by rfl) ?_
    change (H ((t,clamp (box.symm x).1),(box.symm x).2)).2 = (box.symm x).2
    rcases hx with h | h | h
    · exact congrArg Prod.snd (ends t _ _ (Or.inl (clamp_of_nonpos h)))
    · exact congrArg Prod.snd (ends t _ _ (Or.inr (clamp_of_one_le h)))
    · exact congrArg Prod.snd (rim _ _ h)
  · intro t z w
    change box (forward t (box.symm (box (z.val,w)))) = _
    rw [box.symm_apply_apply]
    dsimp [forward]
    rw [clamp_of_time]

theorem attached_graphs_of_motion (box : (ℝ × ℂ) ≃ₜ Space)
    (p q P Q : Time → ℂ) (exterior : Set Space)
    (outside : exterior ⊆ cylinderExterior box)
    (H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ)
    (level : ∀ v, (H v).1 = v.1)
    (start : ∀ z w, H ((0,z),w) = ((0,z),w))
    (rim : ∀ v w, 1 ≤ ‖w‖ → H (v,w) = (v,w))
    (ends : ∀ t z w, z = 0 ∨ z = 1 → H ((t,z),w) = ((t,z),w))
    (marks : ∀ z, H ((1,z),p z) = ((1,z),P z) ∧
      H ((1,z),q z) = ((1,z),Q z)) :
    AmbientIsotopicFixing (cylinderExterior box)
      (exterior ∪ graphStrand box p ∪ graphStrand box q)
      (exterior ∪ graphStrand box P ∪ graphStrand box Q) := by
  obtain ⟨F,cf,ci,st,fix,moves⟩ := extend_cylinder_motion box H level start rim ends
  have ext : F 1 '' exterior = exterior := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [fix 1 y (outside hy)] using! hy
    · intro hx
      exact ⟨x,hx,fix 1 x (outside hx)⟩
  have first : F 1 '' graphStrand box p = graphStrand box P := by
    rw [graphStrand,←range_comp]
    apply congrArg range
    funext z
    change F 1 (box (z.val,p z)) = box (z.val,P z)
    rw [moves,(marks z).1]
  have second : F 1 '' graphStrand box q = graphStrand box Q := by
    rw [graphStrand,←range_comp]
    apply congrArg range
    funext z
    change F 1 (box (z.val,q z)) = box (z.val,Q z)
    rw [moves,(marks z).2]
  exact ⟨F,cf,ci,st,fix,by rw [image_union,image_union,ext,first,second]⟩

end
end Trefoil.RegularResolution
