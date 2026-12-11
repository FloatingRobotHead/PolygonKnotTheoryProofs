import TrexagonCompat
import Trefoil.PlaneMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Trefoil.Cap
open Set Diagram Real Topology
theorem descend {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : C(X,Plane)) (v : C(X,ℝ)) (fib : Function.FactorsThrough v p) :
    ∃ B : C(Plane,ℝ), ∀ x, B (p x) = v x := by
  let pr : C(X,range p) := ⟨Set.rangeFactorization p,p.continuous.subtype_mk _⟩
  have quot : Topology.IsQuotientMap pr := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩) pr.continuous
  have f : Function.FactorsThrough v pr := by intro a b e; exact fib (congrArg Subtype.val e)
  obtain ⟨B,h⟩ := (quot.lift v f).exists_restrict_eq (isCompact_range p.continuous).isClosed
  exact ⟨B,fun u => (DFunLike.congr_fun h (pr u)).trans (DFunLike.congr_fun (quot.lift_comp v f) u)⟩

private theorem shear (swap : Bool) (B : C(Plane,ℝ)) (S : Set Space) :
    AmbientIsotopic S ((fun x : Space => if swap then !₂[x 0,x 1+B (x 0,x 2),x 2]
      else !₂[x 0,x 1,x 2+B (x 0,x 1)]) '' S) := by
  let f (r : ℝ) (x : Space) : Space := if swap then !₂[x 0,x 1+r*B (x 0,x 2),x 2]
    else !₂[x 0,x 1,x 2+r*B (x 0,x 1)]
  have c (r : Time → ℝ) (cr : Continuous r) : Continuous (fun z : Time × Space => f (r z.1) z.2) := by
    dsimp only [f]
    split_ifs
    all_goals
      apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi; intro i
      fin_cases i <;> simp [Function.comp_def] <;> fun_prop
  have cf := c _ continuous_subtype_val
  have cg := c _ continuous_subtype_val.neg
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := f t.val, invFun := f (-t.val)
    left_inv := fun x => by ext i; cases swap <;> fin_cases i <;> simp [f]
    right_inv := fun x => by ext i; cases swap <;> fin_cases i <;> simp [f]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,cg,?_,?_⟩
  · intro x; change f 0 x = x; ext i; cases swap <;> fin_cases i <;> simp [f]
  · apply congrArg (fun k : Space → Space => k '' S)
    funext x; change f 1 x = _; simp [f]

abbrev I := Icc (-1:ℝ) 1
abbrev D := I ⊕ I

def xpos : D → ℝ := Sum.elim Subtype.val Subtype.val
private noncomputable def ypos : D → ℝ :=
  Sum.elim (fun x => sqrt (1-x.val^2)) (fun x => -sqrt (1-x.val^2))

private theorem on_circle : range (fun u : D => !₂[xpos u,ypos u,(0:ℝ)]) = roundCircle := by
  ext x; constructor
  · rintro ⟨u,rfl⟩
    rcases u with u|u
    · exact ⟨arccos u,by simp [xpos,ypos,cos_arccos u.property.1 u.property.2,sin_arccos]⟩
    · exact ⟨-arccos u,by simp [xpos,ypos,cos_arccos u.property.1 u.property.2,sin_arccos]⟩
  · rintro ⟨t,rfl⟩
    let u : I := ⟨cos t,neg_one_le_cos _,cos_le_one _⟩
    have h : sqrt (1-cos t^2) = |sin t| := by
      rw [show 1-cos t^2=sin t^2 by linarith [sin_sq_add_cos_sq t],sqrt_sq_eq_abs]
    by_cases sign : 0 ≤ sin t
    · exact ⟨Sum.inl u,by simp [u,xpos,ypos,h,abs_of_nonneg sign]⟩
    · exact ⟨Sum.inr u,by simp [u,xpos,ypos,h,abs_of_neg (lt_of_not_ge sign)]⟩

theorem graph_cap (y z : C(D,ℝ))
    (ends : ∀ x : I, x.val = -1 ∨ x.val = 1 →
      y (.inl x) = y (.inr x) ∧ z (.inl x) = z (.inr x))
    (sep : ∀ x : I, -1<x.val → x.val<1 → y (.inl x) ≠ y (.inr x)) :
    IsUnknot (range (fun u => !₂[xpos u,y u,z u])) := by
  let cx : C(D,ℝ) := ⟨xpos,continuous_subtype_val.sumElim continuous_subtype_val⟩
  let cy : C(D,ℝ) := ⟨ypos,Continuous.sumElim (by fun_prop) (by fun_prop)⟩
  let p : C(D,Plane) := ⟨fun u => (cx u,y u),cx.continuous.prodMk y.continuous⟩
  let q : C(D,Plane) := ⟨fun u => (cx u,cy u),cx.continuous.prodMk cy.continuous⟩
  have join (x : I) (eq : y (.inl x) = y (.inr x)) : x.val = -1 ∨ x.val = 1 := by
    by_contra! hn
    exact sep x (lt_of_le_of_ne x.property.1 (Ne.symm hn.1)) (lt_of_le_of_ne x.property.2 hn.2) eq
  have yz (x : I) (hx : x.val = -1 ∨ x.val = 1) : ypos (.inl x) = ypos (.inr x) := by
    rcases hx with h|h <;> simp [ypos,h]
  have rev (x : I) (eq : ypos (.inl x) = ypos (.inr x)) : x.val = -1 ∨ x.val = 1 := by
    change sqrt (1-x.val^2) = -sqrt (1-x.val^2) at eq
    by_contra! hn
    have h := mul_pos (sub_pos.mpr (lt_of_le_of_ne x.property.2 hn.2))
      (sub_pos.mpr (lt_of_le_of_ne x.property.1 (Ne.symm hn.1)))
    have pos := Real.sqrt_pos.mpr (show 0<1-x.val^2 by nlinarith)
    linarith
  obtain ⟨B,hB⟩ := descend p (cy-z) (by
    rintro (a|a) (b|b) e <;> have X := congrArg Prod.fst e <;> have Y := congrArg Prod.snd e <;>
      change a.val=b.val at X <;> obtain rfl := Subtype.ext X
    · rfl
    · exact congrArg₂ (· - ·) (yz _ (join _ Y)) (ends _ (join _ Y)).2
    · exact (congrArg₂ (· - ·) (yz _ (join _ Y.symm)) (ends _ (join _ Y.symm)).2).symm
    · rfl)
  obtain ⟨C,hC⟩ := descend q (cy-y) (by
    rintro (a|a) (b|b) e <;> have X := congrArg Prod.fst e <;> have Y := congrArg Prod.snd e <;>
      change a.val=b.val at X <;> obtain rfl := Subtype.ext X
    · rfl
    · exact congrArg₂ (· - ·) Y (ends _ (rev _ Y)).1
    · exact (congrArg₂ (· - ·) Y.symm (ends _ (rev _ Y.symm)).1).symm
    · rfl)
  change ∀ u, B (xpos u,y u) = ypos u-z u at hB
  change ∀ u, C (xpos u,ypos u) = ypos u-y u at hC
  have flatten := shear false (⟨fun w => -w.2,continuous_snd.neg⟩) (range fun u : D => !₂[xpos u,ypos u,ypos u])
  have h₁ := shear false B (range fun u : D => !₂[xpos u,y u,z u])
  have h₂ := shear true C (range fun u : D => !₂[xpos u,y u,ypos u])
  simp [←range_comp,Function.comp_def,hB,hC,add_sub_cancel_left,add_sub_cancel_right] at h₁ h₂ flatten
  unfold IsUnknot
  rw [←on_circle]
  exact h₁.trans (h₂.trans flatten)

end Trefoil.Cap
