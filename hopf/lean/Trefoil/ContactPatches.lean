import TrexagonCompat
import Trefoil.ContactWinding

namespace Trefoil.Tangle
open Set

theorem glue_contact_boxes {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : C(X,ℂ)) (S : ι → Set X) (closed : ∀ i, IsClosed (S i))
    (separate : Pairwise (fun i j => Disjoint (S i) (S j)))
    (patch : ∀ i, C(S i,ℂ)) (nz : ∀ i x, patch i x ≠ 0)
    (matchRim : ∀ i (x : S i), x.val ∈ frontier (S i) → patch i x = f x.val)
    (outside : ∀ x, (∀ i, x ∉ S i) → f x ≠ 0) :
    ∃ g : C(X,ℂ), (∀ x, g x ≠ 0) ∧
      (∀ i (x : S i), g x.val = patch i x) ∧
      (∀ x, (∀ i, x ∉ interior (S i)) → g x = f x) := by
  classical
  let ext (i : ι) (x : X) := if h : x ∈ S i then patch i ⟨x,h⟩ - f x else 0
  have inS (i) (x : S i) : ext i x = patch i x - f x := by simp [ext,x.property]
  have outS {i x} (hx : x ∉ S i) : ext i x = 0 := by simp [ext,hx]
  have off {i x} (hx : x ∉ interior (S i)) : ext i x = 0 := by
    by_cases mem : x ∈ S i
    · have rim : x ∈ frontier (S i) := ⟨subset_closure mem,hx⟩
      simpa [ext,mem] using! sub_eq_zero.mpr (matchRim i ⟨x,mem⟩ rim)
    · exact outS mem
  have cont i : Continuous (ext i) := by
    have first : ContinuousOn (ext i) (S i) := by
      rw [continuousOn_iff_continuous_restrict]
      exact ((patch i).continuous.sub (f.continuous.comp continuous_subtype_val)).congr
        (fun x => (inS i x).symm)
    have second : ContinuousOn (ext i) (interior (S i))ᶜ :=
      continuousOn_const.congr fun x hx => off hx
    apply continuousOn_univ.mp
    have cover : S i ∪ (interior (S i))ᶜ = univ := by
      ext x; simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
      exact or_iff_not_imp_right.mpr (fun h => interior_subset (not_not.mp h))
    rw [←cover]
    exact ContinuousOn.union_of_isClosed first second (closed i) isOpen_interior.isClosed_compl
  let D (i : ι) : C(X,ℂ) := ⟨ext i,cont i⟩
  let g := f + ∑ i, D i
  have value i (x : S i) : g x.val = patch i x := by
    change f x.val + (∑ i, D i) x.val = patch i x
    rw [ContinuousMap.sum_apply,Finset.sum_eq_single i]
    · change f x.val + ext i x.val = patch i x
      rw [inS]; abel
    · intro j _ ne
      exact outS (fun h => Set.disjoint_left.mp (separate ne) h x.property)
    · simp
  have same x (h : ∀ i, x ∉ interior (S i)) : g x = f x := by
    change f x + (∑ i, D i) x = f x
    rw [ContinuousMap.sum_apply,Finset.sum_eq_zero (fun i _ => show D i x = 0 from off (h i)),add_zero]
  refine ⟨g,?_,value,same⟩
  intro x
  by_cases mem : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := mem
    rw [value i ⟨x,hi⟩]; exact nz i _
  · push_neg at mem
    rw [same x (fun i h => mem i (interior_subset h))]
    exact outside x mem

theorem repair_or_stable_box {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : C(X,ℂ)) (S : ι → Set X) (closed : ∀ i, IsClosed (S i))
    (separate : Pairwise (fun i j => Disjoint (S i) (S j)))
    (chart : ∀ i, Time × Time ≃ₜ S i)
    (rim : ∀ i v, v ∈ boxBoundary ↔ ((chart i v).val ∈ frontier (S i)))
    (nzRim : ∀ i x, x ∈ frontier (S i) → f x ≠ 0)
    (outside : ∀ x, (∀ i, x ∉ S i) → f x ≠ 0) :
    (∃ g : C(X,ℂ), (∀ x, g x ≠ 0) ∧
      ∀ x, (∀ i, x ∉ interior (S i)) → g x = f x) ∨
    ∃ i, ∃ δ > 0, ∀ y : ℂ, ‖y‖ < δ → ∃ x ∈ interior (S i), f x = y := by
  classical
  let F (i : ι) : C(Time × Time,ℂ) := (f.restrict (S i)).comp ⟨chart i,(chart i).continuous⟩
  by_cases H : ∀ i, ∃ g : C(Time × Time,ℂ), (∀ v, g v ≠ 0) ∧ EqOn g (F i) boxBoundary
  · choose G nz hg using H
    let patch (i : ι) := (G i).comp ⟨(chart i).symm,(chart i).symm.continuous⟩
    have matchRim (i) (x : S i) (hx : x.val ∈ frontier (S i)) : patch i x = f x.val := by
      have mem := (rim i ((chart i).symm x)).mpr (by simpa using! hx)
      simpa [patch,F] using! hg i mem
    obtain ⟨g,good,_,fix⟩ := glue_contact_boxes f S closed separate patch
      (fun i x => nz i _) matchRim outside
    exact Or.inl ⟨g,good,fix⟩
  · push_neg at H
    obtain ⟨i,hi⟩ := H
    have no : ¬ ∃ g : C(Time × Time,ℂ), (∀ v, g v ≠ 0) ∧ EqOn g (F i) boxBoundary := by
      rintro ⟨g,hg,eq⟩
      exact hi g hg eq
    obtain ⟨δ,hδ,hit⟩ := covers_small_targets (F i)
      (fun v hv => nzRim i _ ((rim i v).mp hv)) no
    refine Or.inr ⟨i,δ,hδ,?_⟩
    intro y hy
    obtain ⟨v,hv,eq⟩ := hit y hy
    refine ⟨(chart i v).val,?_,eq⟩
    by_contra out
    exact hv ((rim i v).mpr ⟨subset_closure (chart i v).property,out⟩)

end Trefoil.Tangle
