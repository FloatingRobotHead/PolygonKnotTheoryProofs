import TrexagonCompat
import GeometricSegments

namespace TrexagonTransfer.PlanarBand.Direct
open Set Trefoil Trefoil.Tangle
noncomputable section

noncomputable def IntervalPL (f : Time → Space) : Prop :=
  ∃ (n : ℕ) (l r : Fin n → Time), (∀ i, l i ≤ r i) ∧ (∀ t, ∃ i, t ∈ Icc (l i) (r i)) ∧
    ∀ i, ∃ L : ℝ →ᵃ[ℝ] Space, ∀ t ∈ Icc (l i) (r i), f t = L t.val

theorem finite_segments_of_PL {f : Time → Space} (h : IntervalPL f) : FiniteSegments (range f) := by
  obtain ⟨n,l,r,ordered,cover,pieces⟩ := h
  have piece (i) : f '' Icc (l i) (r i) = segment ℝ (f (l i)) (f (r i)) := by
    obtain ⟨L,matchL⟩ := pieces i
    rw [matchL (l i) (left_mem_Icc.mpr (ordered i)),matchL (r i) (right_mem_Icc.mpr (ordered i)),
      ←image_segment ℝ,segment_eq_Icc (show (l i).val ≤ (r i).val from ordered i)]
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.val,ht,(matchL t ht).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let t : Time := ⟨x,(l i).property.1.trans hx.1,hx.2.trans (r i).property.2⟩
      exact ⟨t,hx,matchL t hx⟩
  refine ⟨n,f ∘ l,f ∘ r,?_⟩
  ext y
  simp only [mem_iUnion,Function.comp_apply,←piece]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨i,hi⟩ := cover t
    exact ⟨i,t,hi,rfl⟩
  · rintro ⟨i,t,_,rfl⟩
    exact mem_range_self t

end
end TrexagonTransfer.PlanarBand.Direct
