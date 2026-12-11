import TrexagonCompat
import Trefoil.B07RimSphere

namespace TrexagonTransfer.BandAnnulus
open Set Topology
noncomputable section

private theorem closed_of_two_pieces {A B X : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    {j : A → X} {k : B → X} (ej : IsClosedMap j) (ek : IsClosedMap k)
    (cover : ∀ x : X, x∈range j ∨ x∈range k) {V : Set X}
    (hv : IsClosed (j ⁻¹' V)) (hw : IsClosed (k ⁻¹' V)) : IsClosed V := by
  have eq : j '' (j ⁻¹' V) ∪ k '' (k ⁻¹' V)=V := by
    rw [image_preimage_eq_inter_range,image_preimage_eq_inter_range,←inter_union_distrib_left]
    exact inter_eq_left.mpr (fun x _ => cover x)
  rw [←eq]; exact (ej _ hv).union (ek _ hw)

private theorem image_in_piece {A X Y : Type*} {D : Set Y}
    {j : A → X} {f : A → D} {F : X → Y}
    (acts : ∀ a, F (j a)=(f a).val)
    (piece : ∀ x, F x∈D → x∈range j) (U : Set X) :
    ((↑) : D → Y) ⁻¹' (F '' U)=f '' (j ⁻¹' U) := by
  ext y
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨a,rfl⟩ := piece x (eq ▸ y.property)
    exact ⟨a,hx,Subtype.ext ((acts a).symm.trans eq)⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨j a,ha,acts a⟩

theorem paste_exterior_charts {A B X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {j : A → X} {k : B → X} (ej : IsClosedEmbedding j) (ek : IsClosedEmbedding k)
    (source : ∀ x : X, x∈range j ∨ x∈range k)
    {D T : Set Y} (cd : IsClosed D) (ct : IsClosed T) (target : ∀ y : Y, y∈D ∨ y∈T)
    {f : A → D} {g : B → T} (ef : IsEmbedding f) (eg : IsEmbedding g)
    (seam : ∀ a b, j a=k b ↔ (f a).val=(g b).val)
    (first : ∀ a, (f a).val∈T → j a∈range k)
    (second : ∀ b, (g b).val∈D → k b∈range j) :
    ∃ F : X → Y, Continuous F ∧ Function.Injective F ∧
      (IsOpenMap f → IsOpenMap g → IsOpenEmbedding F) ∧ (∀ a, F (j a)=(f a).val) ∧
      ∀ b, F (k b)=(g b).val := by
  classical
  let q : A ⊕ B → X := Sum.elim j k
  let h : A ⊕ B → Y := Sum.elim (fun a => (f a).val) (fun b => (g b).val)
  have onto : Function.Surjective q := by
    intro x; rcases source x with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr b,rfl⟩
  have fiber (u v : A ⊕ B) : q u=q v ↔ h u=h v := by
    cases u with
    | inl a =>
      cases v with
      | inl b => exact ej.injective.eq_iff.trans (Subtype.val_injective.comp ef.injective).eq_iff.symm
      | inr b => exact seam a b
    | inr a =>
      cases v with
      | inl b => exact eq_comm.trans ((seam b a).trans eq_comm)
      | inr b => exact ek.injective.eq_iff.trans (Subtype.val_injective.comp eg.injective).eq_iff.symm
  let F := h ∘ Function.surjInv onto
  have acts (u) : F (q u)=h u := (fiber _ _).mp (Function.surjInv_eq onto _)
  have on1 (a) : F (j a)=(f a).val := acts (.inl a)
  have on2 (b) : F (k b)=(g b).val := acts (.inr b)
  have inj : Function.Injective F := by
    rintro x y eq
    obtain ⟨u,rfl⟩ := onto x; obtain ⟨v,rfl⟩ := onto y
    exact (fiber u v).mpr ((acts u).symm.trans (eq.trans (acts v)))
  have cont : Continuous F := by
    apply continuous_iff_isClosed.mpr; intro V cv
    apply closed_of_two_pieces ej.isClosedMap ek.isClosedMap source
    · have eq : F ∘ j=Subtype.val ∘ f := funext on1
      rw [←preimage_comp,eq]; exact cv.preimage (continuous_subtype_val.comp ef.continuous)
    · have eq : F ∘ k=Subtype.val ∘ g := funext on2
      rw [←preimage_comp,eq]; exact cv.preimage (continuous_subtype_val.comp eg.continuous)
  have mapOpen (opf : IsOpenMap f) (og : IsOpenMap g) : IsOpenMap F := by
    intro U hu
    have hits1 (x) (hx : F x∈D) : x∈range j := by
      rcases source x with in1 | ⟨b,rfl⟩
      · exact in1
      · rw [on2] at hx; exact second b hx
    have hits2 (x) (hx : F x∈T) : x∈range k := by
      rcases source x with ⟨a,rfl⟩ | in2
      · rw [on1] at hx; exact first a hx
      · exact in2
    have cov (y : Y) : y∈range ((↑) : D → Y) ∨ y∈range ((↑) : T → Y) := by
      simpa only [Subtype.range_coe] using! target y
    apply isClosed_compl_iff.mp
    apply closed_of_two_pieces cd.isClosedEmbedding_subtypeVal.isClosedMap
      ct.isClosedEmbedding_subtypeVal.isClosedMap cov
    · rw [preimage_compl,image_in_piece on1 hits1]
      exact (opf _ (hu.preimage ej.continuous)).isClosed_compl
    · rw [preimage_compl,image_in_piece on2 hits2]
      exact (og _ (hu.preimage ek.continuous)).isClosed_compl
  exact ⟨F,cont,inj,fun opf og => isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨cont,inj,mapOpen opf og⟩,on1,on2⟩

end
end TrexagonTransfer.BandAnnulus
