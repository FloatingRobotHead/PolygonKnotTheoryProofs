import TrexagonCompat
import Trefoil.TwoArcDeformation
import AlternateWallCircle

namespace Trefoil.GraphMetric.TwoArcFamily
open Set Topology
noncomputable section
variable {W : Type*} [TopologicalSpace W] (F : TwoArcFamily W)

theorem embedded_circle {w : W} (emb : F.embeddedEdges w) (contacts : F.onlyJoins w) :
    ∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧ range f=F.trace w := by
  let l (s : Time) : Time := ⟨s.val/2,by linarith [s.property.1],by linarith [s.property.2]⟩
  let r (s : Time) : Time := ⟨(1+s.val)/2,by linarith [s.property.1],by linarith [s.property.2]⟩
  let v (s : Time) : Time := ⟨1-s.val,sub_nonneg.mpr s.property.2,by linarith [s.property.1]⟩
  let p (b : Bool) (s : Time) := F.arc w b s
  have con (b : Bool) : Continuous (p b) := (F.values b).comp (continuous_const.prodMk continuous_subtype_val)
  let A := p false ∘ l
  let B := p false ∘ r
  let C := p true ∘ v
  have li : Function.Injective l := fun x y eq => Subtype.ext (by
    have e := congrArg Subtype.val eq; dsimp [l] at e; linarith)
  have ri : Function.Injective r := fun x y eq => Subtype.ext (by
    have e := congrArg Subtype.val eq; dsimp [r] at e; linarith)
  have vi : Function.Injective v := fun x y eq => Subtype.ext (by
    have e := congrArg Subtype.val eq; dsimp [v] at e; linarith)
  have linkAB (s z : Time) : A s=B z ↔ s=1 ∧ z=0 := by
    constructor
    · intro h
      have e := congrArg Subtype.val (emb false h); change s.val/2=(1+z.val)/2 at e
      constructor <;> apply Subtype.ext <;> dsimp <;> linarith [s.property.2,z.property.1]
    · rintro ⟨rfl,rfl⟩; apply congrArg (p false); apply Subtype.ext; norm_num [l,r]
  have linkBC (s z : Time) : B s=C z ↔ s=1 ∧ z=0 := by
    constructor
    · intro h
      obtain ⟨eq,ends⟩ := contacts _ _ h
      have e := congrArg Subtype.val eq; change (1+s.val)/2=1-z.val at e
      rcases ends with zero|one
      · have e' := congrArg Subtype.val zero; change (1+s.val)/2=0 at e'; linarith [s.property.1]
      · have e' := congrArg Subtype.val one; change (1+s.val)/2=1 at e'
        constructor <;> apply Subtype.ext <;> dsimp <;> linarith
    · rintro ⟨rfl,rfl⟩
      change p false (r 1)=p true (v 0)
      rw [show r 1=1 by apply Subtype.ext; norm_num [r],show v 0=1 by apply Subtype.ext; norm_num [v]]
      exact F.joined w _ (.inr rfl)
  have linkCA (s z : Time) : C s=A z ↔ s=1 ∧ z=0 := by
    constructor
    · intro h
      obtain ⟨eq,ends⟩ := contacts _ _ h.symm
      have e := congrArg Subtype.val eq; change z.val/2=1-s.val at e
      rcases ends with zero|one
      · have e' := congrArg Subtype.val zero; change z.val/2=0 at e'
        constructor <;> apply Subtype.ext <;> dsimp <;> linarith
      · have e' := congrArg Subtype.val one; change z.val/2=1 at e'; linarith [z.property.2]
    · rintro ⟨rfl,rfl⟩
      change p true (v 1)=p false (l 0)
      rw [show v 1=0 by apply Subtype.ext; norm_num [v],show l 0=0 by apply Subtype.ext; norm_num [l]]
      exact (F.joined w _ (.inl rfl)).symm
  have full := Tangle.triangle_circle A B C ((con false).comp (show Continuous l by dsimp [l]; fun_prop))
    ((con false).comp (show Continuous r by dsimp [r]; fun_prop))
    ((con true).comp (show Continuous v by dsimp [v]; fun_prop))
    ((emb false).comp li) ((emb false).comp ri) ((emb true).comp vi) linkAB linkBC linkCA
  refine ⟨_,full.1,full.2.trans ?_⟩
  ext x; constructor
  · rintro ((⟨s,rfl⟩|⟨s,rfl⟩)|⟨s,rfl⟩)
    · exact mem_iUnion.mpr ⟨false,mem_range_self (l s)⟩
    · exact mem_iUnion.mpr ⟨false,mem_range_self (r s)⟩
    · exact mem_iUnion.mpr ⟨true,mem_range_self (v s)⟩
  · intro hx; obtain ⟨b,s,rfl⟩ := mem_iUnion.mp hx
    cases b
    · by_cases half : s.val≤1/2
      · let z : Time := ⟨2*s.val,by linarith [s.property.1],by linarith⟩
        exact .inl (.inl ⟨z,congrArg (p false) (show l z=s by apply Subtype.ext; dsimp [l,z]; ring)⟩)
      · let z : Time := ⟨2*s.val-1,by linarith,by linarith [s.property.2]⟩
        exact .inl (.inr ⟨z,congrArg (p false) (show r z=s by apply Subtype.ext; dsimp [r,z]; ring)⟩)
    · exact .inr ⟨v s,congrArg (p true) (show v (v s)=s by apply Subtype.ext; dsimp [v]; ring)⟩
end
end Trefoil.GraphMetric.TwoArcFamily
