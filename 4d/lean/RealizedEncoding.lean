import WeightPatterns
import KnotRemanence.LongDiagramRemanence
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset
noncomputable section

/-- An actual complete based diagram automatically admits ordered positions.
The integer position is the rank of the visit among its finitely many original
real parameters. Crossing names can be arbitrary, including unused names. -/
theorem encodes_realized {A : Type*} [Fintype A] [DecidableEq A] {f : ℝ → PullSpace}
    (B : DiagramData A) (rep : RealizesLongDiagram f B) :
    ∃ X : Node, Nonempty (Encodes X B) := by
  classical
  obtain ⟨_,_,τ,inj,order,_,_,_⟩ := rep
  let L := {a : A // B.present a = true}
  let E : A ↪ ℕ := (Fintype.equivFin A).toEmbedding.trans Fin.valEmbedding
  let visits := Finset.univ.image τ
  let rk (x : L × Bool) : ℕ :=
    ((visits.orderIsoOfFin rfl).symm ⟨τ x,mem_image_of_mem τ (mem_univ _)⟩).val
  have lt (x y : L × Bool) : rk x < rk y ↔ τ x < τ y :=
    (visits.orderIsoOfFin rfl).symm.lt_iff_lt
  have ri : Function.Injective rk := by
    intro x y eq; apply inj
    exact le_antisymm (le_of_not_gt (fun hi => ((lt y x).mpr hi).ne eq.symm))
      (le_of_not_gt (fun hi => ((lt x y).mpr hi).ne eq))
  let atLabel (a : A) (e : Bool) : ℕ :=
    if h : B.present a = true then rk (⟨a,h⟩,Bool.xor e (flipBit B a)) else 0
  let lookup := Function.extend E atLabel (fun _ _ => 0)
  let pos := fun q : ℕ × Bool => lookup q.1 q.2
  have pe (a : A) (ha : B.present a = true) (e : Bool) :
      pos (E a,e) = rk (⟨a,ha⟩,Bool.xor e (flipBit B a)) := by
    change Function.extend E atLabel _ (E a) e = _
    rw [E.injective.extend_apply]; simp [atLabel,ha]
  let fw := Function.extend E (fun a => Bool.xor (B.direction a) (flipBit B a)) (fun _ => false)
  let sg := Function.extend E B.sign (fun _ => false)
  let W : GPVPositionedWord := ⟨∅,B.activeArrows.image E,pos,fw⟩
  have original (a : A) (ha : a ∈ B.activeArrows) : B.present a = true := (mem_filter.mp ha).2
  have origlt (a : A) (ha : B.present a = true) :
      pos (E a,false) < pos (E a,true) := by
    rw [pe a ha false,pe a ha true,lt]
    let i : L := ⟨a,ha⟩
    have hv := order (i,false) (i,true)
    change B.before (a,false) (a,true) = true ↔ τ (i,false) < τ (i,true) at hv
    cases hb : B.before (a,false) (a,true)
    · have ne : τ (i,true) ≠ τ (i,false) := inj.ne (by simp)
      simpa [flipBit,hb] using lt_of_le_of_ne (le_of_not_gt (fun x => Bool.false_ne_true (hb.symm.trans (hv.mpr x)))) ne
    · simpa [flipBit,hb] using hv.mp hb
  have carrier (a : ℕ) (h : W.Active a) : ∃ i ∈ B.activeArrows, E i = a := by
    rcases h with ha|ha
    · exact mem_image.mp ha
    · exact (notMem_empty _ ha).elim
  have ho : W.Ordered := by
    refine ⟨by simp [W],?_,?_⟩
    · rintro ⟨a,u⟩ ha ⟨b,v⟩ hb eq
      obtain ⟨a,ha0,rfl⟩ := carrier a ha
      obtain ⟨b,hb0,rfl⟩ := carrier b hb
      change pos (E a,u) = pos (E b,v) at eq
      rw [pe a (original _ ha0),pe b (original _ hb0)] at eq
      have same := ri eq
      have ab : a=b := congrArg (fun z : L × Bool => z.1.val) same
      subst b
      have uv := congrArg Prod.snd same
      change Bool.xor u (flipBit B a) = Bool.xor v (flipBit B a) at uv
      cases u <;> cases v <;> cases flipBit B a <;> simp_all
    · intro a ha
      obtain ⟨a,ha0,rfl⟩ := carrier a ha
      exact origlt a (original _ ha0)
  refine ⟨(⟨W,ho⟩,sg),⟨⟨E,rfl,rfl,fun a _ => E.injective.extend_apply B.sign (fun _ => false) a,
    fun a _ => E.injective.extend_apply (fun b => Bool.xor (B.direction b) (flipBit B b)) (fun _ => false) a,?_⟩⟩⟩
  intro a ha b hb u v
  have pa := original _ ha
  have pb := original _ hb
  change decide (pos (E a,u) < pos (E b,v)) = _
  rw [pe a pa,pe b pb]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,lt]
  exact (order (⟨a,pa⟩,Bool.xor u (flipBit B a)) (⟨b,pb⟩,Bool.xor v (flipBit B b))).symm

#print axioms encodes_realized
end
end KnotRemanence.GPVPositionedWord.Weight
