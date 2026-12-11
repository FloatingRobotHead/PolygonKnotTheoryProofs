import TrexagonCompat
import ConnectedBandSource

namespace TrexagonTransfer.SourceText.FixedPL
open Set Topology Trefoil Trefoil.Tangle PlanarBand.Direct
noncomputable section

local instance : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩

private theorem trimmed_between (f : Time → Time) (cf : Continuous f) {x y a b : Time}
    (xy : x ≤ y) (fx : f x = a) (fy : f y = b) (ab : a ≠ b) :
    ∃ l r : Time, l < r ∧ f l = a ∧ f r = b ∧
      ∀ t ∈ Ioo l r, f t ≠ a ∧ f t ≠ b := by
  let Y := Icc x y ∩ {t : Time | f t = b}
  have closedY : IsClosed Y := isClosed_Icc.inter (isClosed_eq cf continuous_const)
  obtain ⟨r,hr,first⟩ := closedY.isCompact.exists_isMinOn
    (show Y.Nonempty from ⟨y,⟨xy,le_rfl⟩,fy⟩) continuous_id.continuousOn
  let X := Icc x r ∩ {t : Time | f t = a}
  have closedX : IsClosed X := isClosed_Icc.inter (isClosed_eq cf continuous_const)
  obtain ⟨l,hl,last⟩ := closedX.isCompact.exists_isMaxOn
    (show X.Nonempty from ⟨x,⟨le_rfl,hr.1.1⟩,fx⟩) continuous_id.continuousOn
  have lr : l < r := lt_of_le_of_ne hl.1.2 (fun eq => ab (hl.2.symm.trans ((congrArg f eq).trans hr.2)))
  refine ⟨l,r,lr,hl.2,hr.2,fun t ht => ⟨?_,?_⟩⟩
  · intro h
    exact (not_le_of_gt ht.1) (last (show t ∈ X from ⟨⟨hl.1.1.trans ht.1.le,ht.2.le⟩,h⟩))
  · intro h
    exact (not_le_of_gt ht.2) (first (show t ∈ Y from ⟨⟨hl.1.1.trans ht.1.le,ht.2.le.trans hr.1.2⟩,h⟩))

theorem spanning_subarc_of_single_arc {K₀ K₁ D : Set S} {b : Sq → S}
    (eb : IsEmbedding b) (att₀ : ∀ x : Time, b (x,0) ∈ K₀)
    (att₁ : ∀ x : Time, b (x,1) ∈ K₁) (sep : Separates D K₀ K₁)
    (single : SingleBandArc b D) :
    ∃ (q : Time → Sq), IsEmbedding q ∧ (∀ p, p ∈ range q ↔ b p ∈ D) ∧
      ∃ l r : Time, l < r ∧
        (((q l).1 = 0 ∧ (q r).1 = 1) ∨ ((q l).1 = 1 ∧ (q r).1 = 0)) ∧
        ∀ t ∈ Ioo l r, 0 < (q t).1 ∧ (q t).1 < 1 := by
  obtain ⟨e⟩ := single
  let inc : (range b ∩ D : Set S) → range b := Set.inclusion inter_subset_left
  have ei : IsEmbedding inc := IsEmbedding.inclusion _
  let q := eb.toHomeomorph.symm ∘ inc ∘ e
  have eqb (t : Time) : b (q t) = (e t).val :=
    congrArg Subtype.val (eb.toHomeomorph.apply_symm_apply (inc (e t)))
  have eq : IsEmbedding q := eb.toHomeomorph.symm.isEmbedding.comp (ei.comp e.isEmbedding)
  have hit (p : Sq) : p ∈ range q ↔ b p ∈ D := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [eqb]
      exact (e t).property.2
    · intro h
      let v : (range b ∩ D : Set S) := ⟨b p,mem_range_self _,h⟩
      obtain ⟨t,ht⟩ := e.surjective v
      exact ⟨t,eb.injective ((eqb t).trans (congrArg Subtype.val ht))⟩
  have rail (x : Time) : ∃ t, (q t).1 = x := by
    obtain ⟨u,hu⟩ := edge_meets_separator sep (fun u => b (x,u))
      (eb.continuous.comp (continuous_const.prodMk continuous_id)) (att₀ x) (att₁ x)
    obtain ⟨t,ht⟩ := (hit (x,u)).mpr hu
    exact ⟨t,congrArg Prod.fst ht⟩
  obtain ⟨x,hx⟩ := rail 0
  obtain ⟨y,hy⟩ := rail 1
  let f (t : Time) := (q t).1
  have cf : Continuous f := continuous_fst.comp eq.continuous
  refine ⟨q,eq,hit,?_⟩
  rcases le_total x y with xy | yx
  · obtain ⟨l,r,lr,hl,hr,avoid⟩ := trimmed_between f cf xy hx hy zero_ne_one
    exact ⟨l,r,lr,Or.inl ⟨hl,hr⟩,fun t ht =>
      ⟨lt_of_le_of_ne bot_le (avoid t ht).1.symm,lt_of_le_of_ne le_top (avoid t ht).2⟩⟩
  · obtain ⟨l,r,lr,hl,hr,avoid⟩ := trimmed_between f cf yx hy hx one_ne_zero
    exact ⟨l,r,lr,Or.inr ⟨hl,hr⟩,fun t ht =>
      ⟨lt_of_le_of_ne bot_le (avoid t ht).2.symm,lt_of_le_of_ne le_top (avoid t ht).1⟩⟩

end
end TrexagonTransfer.SourceText.FixedPL
