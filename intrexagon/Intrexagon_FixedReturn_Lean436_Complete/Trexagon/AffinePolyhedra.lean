import TrexagonCompat
import TrexagonBandCore

namespace TrexagonTransfer.PlanarBand
open Set Trefoil
noncomputable section

namespace Polyhedral
variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

private theorem value (f : E →ᵃ[ℝ] D) (x : E) : f x = f.linear x + f 0 :=
  congrFun f.decomp x

theorem affine_le (f : E →ᵃ[ℝ] ℝ) (c : ℝ) : Polyhedral {x | f x ≤ c} := by
  convert! Polyhedral.le f.linear (c - f 0) using 1
  ext x
  change f x ≤ c ↔ f.linear x ≤ c - f 0
  rw [value f x]
  constructor <;> intro h <;> linarith

theorem affine_preimage {s : Set D} (hs : Polyhedral s) (f : E →ᵃ[ℝ] D) :
    Polyhedral (f ⁻¹' s) := by
  induction hs with
  | empty => exact .empty
  | univ => exact .univ
  | le a c => exact affine_le (a.toAffineMap.comp f) c
  | ge a c =>
    convert! affine_le (-(a.toAffineMap.comp f)) (-c) using 1
    ext x
    change c ≤ a (f x) ↔ -a (f x) ≤ -c
    exact neg_le_neg_iff.symm
  | inter _ _ h k => exact h.inter k
  | union _ _ h k => exact h.union k

theorem finite_union {ι : Type*} (s : Finset ι) (A : ι → Set E)
    (pieces : ∀ i ∈ s, Polyhedral (A i)) : Polyhedral (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (Polyhedral.empty : Polyhedral (∅ : Set E))
  | @insert i s hi ih =>
    simpa using! (pieces i (Finset.mem_insert_self ..)).union
      (ih (fun j hj => pieces j (Finset.mem_insert_of_mem hj)))

private theorem finite_all {ι : Type*} (s : Finset ι) (A : ι → Set E)
    (pieces : ∀ i ∈ s, Polyhedral (A i)) : Polyhedral {x | ∀ i ∈ s, x ∈ A i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (Polyhedral.univ : Polyhedral (Set.univ : Set E))
  | @insert i s hi ih =>
    convert! (pieces i (Finset.mem_insert_self ..)).inter
      (ih (fun j hj => pieces j (Finset.mem_insert_of_mem hj))) using 1
    ext x
    simp

private abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ᵃ[ℝ] ℝ
private noncomputable def cut (L : List (Form E)) : Set E := {x | ∀ f ∈ L, f x ≤ 0}

private inductive Cells (E : Type*) [AddCommGroup E] [Module ℝ E] : Set E → Prop
  | empty : Cells E ∅
  | basic (L : List (Form E)) : Cells E (cut L)
  | join {s t} : Cells E s → Cells E t → Cells E (s ∪ t)

private theorem cells_inter {s t : Set E} (h : Cells E s) (k : Cells E t) : Cells E (s ∩ t) := by
  induction h with
  | empty => simpa using! (Cells.empty : Cells E ∅)
  | basic L =>
    induction k with
    | empty => simpa using! (Cells.empty : Cells E ∅)
    | basic M =>
      convert! Cells.basic (L ++ M) using 1
      ext x
      simp [cut, List.mem_append, or_imp, forall_and]
    | join _ _ a b => simpa only [inter_union_distrib_left] using! a.join b
  | join _ _ a b => simpa only [union_inter_distrib_right] using! a.join b

private theorem decompose {s : Set E} (p : Polyhedral s) : Cells E s := by
  induction p with
  | empty => exact .empty
  | univ => convert! Cells.basic ([] : List (Form E)) using 1; ext; simp [cut]
  | le f c =>
    convert! Cells.basic [f.toAffineMap - AffineMap.const ℝ E c] using 1
    ext x
    simp [cut,sub_nonpos]
  | ge f c =>
    convert! Cells.basic [AffineMap.const ℝ E c - f.toAffineMap] using 1
    ext x
    simp [cut,sub_nonpos]
  | inter _ _ a b => exact cells_inter a b
  | union _ _ a b => exact a.join b

private theorem separate (L : List (Form (ℝ × E))) :
    ∃ (base : Set E) (lo hi : Finset (Form E)), Polyhedral base ∧
      ∀ (r : ℝ) (x : E), (r,x) ∈ cut L ↔
        x ∈ base ∧ (∀ l ∈ lo, l x ≤ r) ∧ (∀ u ∈ hi, r ≤ u x) := by
  classical
  induction L with
  | nil =>
    exact ⟨Set.univ,∅,∅,.univ,by simp [cut]⟩
  | cons f L ih =>
    obtain ⟨base,lo,hi,pb,h⟩ := ih
    let c := f.linear (1,0)
    let b := f.comp (LinearMap.inr ℝ ℝ E).toAffineMap
    have form (r : ℝ) (x : E) : f (r,x) = r*c + b x := by
      have eq : (r,x) = r • ((1,0) : ℝ × E) + (0,x) := by simp
      rw [eq, value f, map_add, map_smul]
      change r*c + f.linear (0,x) + f 0 = r*c + f (0,x)
      rw [value f (0,x)]
      ring
    have cons_iff (r : ℝ) (x : E) : (r,x) ∈ cut (f :: L) ↔
        r*c + b x ≤ 0 ∧ x ∈ base ∧ (∀ l ∈ lo, l x ≤ r) ∧ (∀ u ∈ hi, r ≤ u x) := by
      rw [← h, ← form]
      simp [cut]
    let bound : Form E := (-c⁻¹) • b
    have bound_eq (x : E) : bound x = -b x / c := by
      change -c⁻¹ * b x = _
      ring
    rcases lt_trichotomy c 0 with neg | zero | pos
    · refine ⟨base,insert bound lo,hi,pb,?_⟩
      intro r x
      have switch : r*c + b x ≤ 0 ↔ bound x ≤ r := by
        rw [bound_eq, div_le_iff_of_neg neg]
        constructor <;> intro h' <;> linarith
      rw [cons_iff, switch]
      simp only [Finset.forall_mem_insert]
      tauto
    · refine ⟨base ∩ {x | b x ≤ 0},lo,hi,pb.inter (affine_le b 0),?_⟩
      intro r x
      rw [cons_iff,zero]
      simp only [mul_zero,zero_add,mem_inter_iff,mem_setOf_eq]
      tauto
    · refine ⟨base,lo,insert bound hi,pb,?_⟩
      intro r x
      have switch : r*c + b x ≤ 0 ↔ r ≤ bound x := by
        rw [bound_eq, le_div_iff₀ pos]
        constructor <;> intro h' <;> linarith
      rw [cons_iff, switch]
      simp only [Finset.forall_mem_insert]
      tauto

private theorem bounds_feasible (lo hi : Finset (Form E)) (x : E) :
    (∃ r : ℝ, (∀ l ∈ lo, l x ≤ r) ∧ ∀ u ∈ hi, r ≤ u x) ↔
      ∀ l ∈ lo, ∀ u ∈ hi, l x ≤ u x := by
  classical
  constructor
  · rintro ⟨r,lower,upper⟩ l hl u hu
    exact (lower l hl).trans (upper u hu)
  · intro h
    by_cases ne : lo.Nonempty
    · let vals := lo.image fun l => l x
      have nonempty : vals.Nonempty := ne.image _
      obtain ⟨l,hl,eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals nonempty)
      exact ⟨_,fun k hk => Finset.le_max' vals _ (Finset.mem_image_of_mem _ hk),
        fun u hu => eq ▸ h l hl u hu⟩
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      by_cases up : hi.Nonempty
      · let vals := hi.image fun u => u x
        exact ⟨vals.min' (up.image _), by simp [empty],
          fun u hu => Finset.min'_le vals _ (Finset.mem_image_of_mem _ hu)⟩
      · exact ⟨0, by simp [empty], by simp [Finset.not_nonempty_iff_eq_empty.mp up]⟩

theorem project {s : Set (ℝ × E)} (ps : Polyhedral s) : Polyhedral (Prod.snd '' s) := by
  classical
  have cells := decompose ps
  clear ps
  induction cells with
  | empty => simpa using! (Polyhedral.empty : Polyhedral (∅ : Set E))
  | join _ _ a b => simpa only [Set.image_union] using! a.union b
  | basic L =>
    obtain ⟨base,lo,hi,pb,desc⟩ := separate L
    let compares (l u : Form E) : Set E := {x | (l-u) x ≤ 0}
    have allPoly := finite_all lo (fun l => {x | ∀ u ∈ hi, x ∈ compares l u})
      (fun l _ => finite_all hi (compares l) (fun u _ => affine_le (l-u) 0))
    convert! pb.inter allPoly using 1
    ext x
    change (∃ p, p ∈ cut L ∧ p.2 = x) ↔ x ∈ base ∧ ∀ l ∈ lo, ∀ u ∈ hi, (l-u) x ≤ 0
    simp only [AffineMap.coe_sub, Pi.sub_apply, sub_nonpos, ← bounds_feasible]
    constructor
    · rintro ⟨⟨r,y⟩,hr,rfl⟩
      obtain ⟨hb,hl,hu⟩ := (desc r y).mp hr
      exact ⟨hb,r,hl,hu⟩
    · rintro ⟨hb,r,hl,hu⟩
      exact ⟨(r,x),(desc r x).mpr ⟨hb,hl,hu⟩,rfl⟩

private abbrev GraphVars := ℝ × ℝ × ℝ × Space
private noncomputable def tail1 := LinearMap.snd ℝ ℝ (ℝ × ℝ × Space)
private noncomputable def tail2 := (LinearMap.snd ℝ ℝ (ℝ × Space)).comp tail1
private noncomputable def argument : GraphVars →ₗ[ℝ] MaterialModel.V :=
  (LinearMap.fst ℝ ℝ _).prod (((LinearMap.fst ℝ ℝ _).comp tail1).prod
    ((LinearMap.fst ℝ ℝ _).comp tail2))
private noncomputable def output : GraphVars →ₗ[ℝ] Space := (LinearMap.snd ℝ ℝ Space).comp tail2

private theorem space_zero : Polyhedral ({0} : Set Space) := by
  let coords := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearMap
  let proj (i : Fin 3) := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp coords
  convert! finite_all (Finset.univ : Finset (Fin 3)) (fun i => {x | proj i x = 0})
    (fun i _ => fiber (proj i) 0) using 1
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, Finset.mem_univ, forall_true_left]
  exact ⟨fun e => e ▸ fun i => (proj i).map_zero, fun h => by ext i; exact h i⟩

theorem affine_image {s : Set MaterialModel.V} (ps : Polyhedral s)
    (f : MaterialModel.V →ᵃ[ℝ] Space) : Polyhedral (f '' s) := by
  let diff := f.comp argument.toAffineMap - output.toAffineMap
  let graph : Set GraphVars := (argument ⁻¹' s) ∩ (diff ⁻¹' {0})
  have hg : Polyhedral graph := (ps.precomp argument).inter (space_zero.affine_preimage diff)
  convert! ((hg.project).project).project using 1
  ext y
  constructor
  · rintro ⟨⟨x₁,x₂,x₃⟩,hx,rfl⟩
    let v : GraphVars := (x₁,x₂,x₃,f (x₁,x₂,x₃))
    have hv : v ∈ graph := ⟨hx, by change f (x₁,x₂,x₃) - f (x₁,x₂,x₃) = 0; exact sub_self _⟩
    exact ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
    exact ⟨argument v,hv.1,sub_eq_zero.mp hv.2⟩

end Polyhedral
end
end TrexagonTransfer.PlanarBand
