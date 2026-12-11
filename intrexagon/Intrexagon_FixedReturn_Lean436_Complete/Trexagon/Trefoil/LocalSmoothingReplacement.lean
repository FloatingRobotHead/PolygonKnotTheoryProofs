import TrexagonCompat
import Trefoil.ProtectedSwitchReduction

namespace Trefoil.Tangle
open Set Metric Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

noncomputable def SeparatedSmoothing (W : Space ≃ₜ Space) (r : ℝ) (S : Set Space) : Prop :=
  ∃ f g : AddCircle (3 : ℝ) → Space, IsEmbedding f ∧ IsEmbedding g ∧
    S = range f ∪ range g ∧ MapsTo W (range f) (ball 0 r) ∧
    MapsTo W (range g) (closedBall 0 r)ᶜ

theorem SeparatedSmoothing.replace_in_room {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {W : Space ≃ₜ Space} {r : ℝ} {S T O : Set Space}
    (original : SeparatedSmoothing W r S) (opened : IsOpen O)
    (p q : D → Space) (ep : IsEmbedding p) (eq : IsEmbedding q)
    (locality : ∀ d, q d = p d ∨ (p d ∈ O ∧ q d ∈ O))
    (oldTrace : range p ⊆ S) (exhaust : S ∩ O ⊆ range p)
    (target : T = (S \ O) ∪ range q)
    (side : MapsTo W O (ball 0 r) ∨ MapsTo W O (closedBall 0 r)ᶜ) :
    SeparatedSmoothing W r T := by
  classical
  let f (x : Space) : Space := if hx : x ∈ range p then
    q (ep.toHomeomorph.symm ⟨x,hx⟩) else x
  have on (d : D) : f (p d) = q d := by
    have h : (⟨p d,mem_range_self d⟩ : range p) = ep.toHomeomorph d := rfl
    simp [f,h]
  have action (x : Space) : f x = x ∨ (x ∈ O ∧ f x ∈ O) := by
    by_cases h : x ∈ range p
    · obtain ⟨d,rfl⟩ := h
      rw [on]
      exact locality d
    · exact .inl (by simp only [f,dif_neg h])
  have fixed (x : Space) (outside : x ∉ O) : f x = x :=
    (action x).resolve_right (fun h => outside h.1)
  have stays {x : Space} (inside : x ∈ O) : f x ∈ O :=
    (action x).elim (fun h => h.symm ▸ inside) And.right
  have carry : S ⊆ Oᶜ ∪ range p := fun x hx => by
    by_cases h : x ∈ O
    · exact .inr (exhaust ⟨hx,h⟩)
    · exact .inl h
  have cont : ContinuousOn f (Oᶜ ∪ range p) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ opened.isClosed_compl (isCompact_range ep.continuous).isClosed
    · exact continuous_id.continuousOn.congr fixed
    · apply continuousOn_iff_continuous_restrict.mpr
      have restrict : (range p).domRestrict f = q ∘ ep.toHomeomorph.symm := by
        funext x
        obtain ⟨_,d,rfl⟩ := x
        exact (on d).trans (congrArg q (ep.toHomeomorph.symm_apply_apply d).symm)
      rw [restrict]
      exact eq.continuous.comp ep.toHomeomorph.symm.continuous
  have inj : InjOn f S := by
    intro x hx y hy same
    by_cases xi : x ∈ O
    · have yi : y ∈ O := by
        exact Classical.byContradiction (fun yo => yo (fixed y yo ▸ same ▸ stays xi))
      obtain ⟨a,rfl⟩ := exhaust ⟨hx,xi⟩
      obtain ⟨b,rfl⟩ := exhaust ⟨hy,yi⟩
      exact congrArg p (eq.injective ((on a).symm.trans (same.trans (on b))))
    · have yo : y ∉ O := by
        intro yi
        exact xi (fixed x xi ▸ same.symm ▸ stays yi)
      rwa [fixed x xi,fixed y yo] at same
  have image : f '' S = T := by
    rw [target]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases xi : x ∈ O
      · obtain ⟨d,rfl⟩ := exhaust ⟨hx,xi⟩
        exact .inr ⟨d,(on d).symm⟩
      · exact .inl ((fixed x xi).symm ▸ ⟨hx,xi⟩)
    · rintro (⟨hS,ho⟩ | ⟨d,rfl⟩)
      · exact ⟨y,hS,fixed y ho⟩
      · exact ⟨p d,oldTrace (mem_range_self d),on d⟩
  obtain ⟨g,h,eg,eh,union,left,right⟩ := original
  have emb {c : AddCircle (3:ℝ) → Space} (ec : IsEmbedding c) (sub : range c ⊆ S) :
      IsEmbedding (f ∘ c) := by
    have mem (d) := sub (mem_range_self d)
    exact ((cont.comp_continuous ec.continuous (fun d => carry (mem d))).isClosedEmbedding
      (fun x y same => ec.injective (inj (mem x) (mem y) same))).isEmbedding
  refine ⟨f ∘ g,f ∘ h,emb eg (union ▸ subset_union_left),emb eh (union ▸ subset_union_right),?_,?_,?_⟩
  · rw [←image,union,image_union,range_comp,range_comp]
  · rintro _ ⟨u,rfl⟩
    rcases action (g u) with same | ⟨old,new⟩
    · simpa only [Function.comp_apply,same] using! left (mem_range_self u)
    · exact side.elim (fun inside => inside new) (fun outside =>
        (outside old (ball_subset_closedBall (left (mem_range_self u)))).elim)
  · rintro _ ⟨u,rfl⟩
    rcases action (h u) with same | ⟨old,new⟩
    · simpa only [Function.comp_apply,same] using! right (mem_range_self u)
    · exact side.elim (fun inside =>
        (right (mem_range_self u) (ball_subset_closedBall (inside old))).elim) (fun outside => outside new)

end
end Trefoil.Tangle
