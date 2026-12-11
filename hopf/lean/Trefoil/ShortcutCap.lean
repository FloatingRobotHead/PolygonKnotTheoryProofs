import TrexagonCompat
import Trefoil.Cap
import Trefoil.Normalize

namespace Trefoil.Cap
open Set

theorem graph_pair {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f g : C(X,Space)) (e : X ≃ₜ I) (c d : ℝ) (hc : 0<c)
    (xf : ∀ u, c*f u 0+d=(e u).val) (xg : ∀ u, c*g u 0+d=(e u).val)
    (ends : ∀ u, (e u).val = -1 ∨ (e u).val = 1 → f u=g u)
    (sep : ∀ u, -1<(e u).val → (e u).val<1 → f u 1 ≠ g u 1) :
    IsUnknot (range f ∪ range g) := by
  let A : Magnification := ⟨![c,1,1],by intro i; fin_cases i <;> simp [hc],!₂[d,0,0],0⟩
  let S (u : D) := Sum.elim (fun x => f (e.symm x)) (fun x => g (e.symm x)) u
  have cont : Continuous S := (f.continuous.comp e.symm.continuous).sumElim
    (g.continuous.comp e.symm.continuous)
  let coord (i : Fin 3) : C(D,ℝ) := ⟨fun u => S u i,(EuclideanSpace.proj i).continuous.comp cont⟩
  have cap := graph_cap (coord 1) (coord 2) (by
    intro u hu
    have eq := ends (e.symm u) (by simpa using! hu)
    exact ⟨congrArg (fun x : Space => x 1) eq,congrArg (fun x : Space => x 2) eq⟩)
    (by intro u h k; exact sep (e.symm u) (by simpa) (by simpa))
  have R : range S = range f ∪ range g := by
    ext x; constructor
    · rintro ⟨u,rfl⟩; cases u with
      | inl u => exact Or.inl ⟨_,rfl⟩
      | inr u => exact Or.inr ⟨_,rfl⟩
    · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
      · exact ⟨.inl (e u),by simp [S]⟩
      · exact ⟨.inr (e u),by simp [S]⟩
  have H := A.transport (range S)
  rw [←range_comp] at H
  have E : A.map ∘ S = fun u => !₂[xpos u, coord 1 u,coord 2 u] := by
    funext u; ext i
    cases u with
    | inl x => fin_cases i <;> simp [A,Magnification.map,coord,S,xpos,xf]
    | inr x => fin_cases i <;> simp [A,Magnification.map,coord,S,xpos,xg]
  rw [E,R] at H
  exact H.trans cap

theorem shortcut_unknot (K : AnalyticKnot) {a b : ℝ} (ab : a<b)
    (mono : StrictMonoOn (fun t => K.curve t 0) (Icc a b))
    (apart : ∀ t ∈ Ioo a b, ∀ s ∈ Icc (0:ℝ) 1,
      K.curve t 0 = edge (K.curve b) (K.curve a) s 0 →
      K.curve t 1 ≠ edge (K.curve b) (K.curve a) s 1) :
    IsUnknot (shortcut K a b) := by
  let X := Icc a b
  let x (t : ℝ) : ℝ := K.curve t 0
  have cx : Continuous K.curve := continuous_iff_continuousAt.mpr fun t => (K.analytic t trivial).continuousAt
  have cX : Continuous x := (EuclideanSpace.proj 0).continuous.comp cx
  have ha : a ∈ X := left_mem_Icc.mpr ab.le
  have hb : b ∈ X := right_mem_Icc.mpr ab.le
  have gap : 0 < x b-x a := sub_pos.mpr (mono ha hb ab)
  let c := 2/(x b-x a)
  let d := -1-c*x a
  let w (t : ℝ) : ℝ := c*x t+d
  have cp : 0<c := div_pos (by norm_num) gap
  have wa : w a = -1 := by dsimp [w,d]; ring
  have wb : w b = 1 := by dsimp [w,d,c]; field_simp [gap.ne'] <;> ring
  have cw : Continuous w := by dsimp [w]; fun_prop
  have wm : StrictMonoOn w X := fun _ hu _ hv lt => add_lt_add_left (mul_lt_mul_of_pos_left (mono hu hv lt) cp) _
  have into (u : X) : w u ∈ I := ⟨wa ▸ wm.monotoneOn ha u.property u.property.1,
    wb ▸ wm.monotoneOn u.property hb u.property.2⟩
  let F (u : X) : I := ⟨w u,into u⟩
  have sur : Function.Surjective F := by
    intro v
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc ab.le cw.continuousOn
      (show v.val ∈ Icc (w a) (w b) by rw [wa,wb]; exact v.property)
    exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  let E := Equiv.ofBijective F ⟨fun u v h => Subtype.ext (wm.injOn u.property v.property (congrArg Subtype.val h)),sur⟩
  have cE : Continuous E := (cw.comp continuous_subtype_val).subtype_mk _
  let e := cE.homeoOfEquivCompactToT2
  let par (u : X) : ℝ := (1-w u)/2
  have pv (u : X) : par u ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h,k⟩ := into u
    exact ⟨div_nonneg (sub_nonneg.mpr k) (by norm_num), (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [h])⟩
  let f : C(X,Space) := ⟨fun u => K.curve u,cx.comp continuous_subtype_val⟩
  let g : C(X,Space) := ⟨fun u => edge (K.curve b) (K.curve a) (par u),by dsimp [par,edge]; fun_prop⟩
  have gx (u : X) : c*g u 0+d = w u := by
    change c*((1-par u)*x b+par u*x a)+d=w u
    have eq : c*x b+d=1 := wb
    have eq' : c*x a+d= -1 := wa
    calc
      _ = (1-par u)*(c*x b+d)+par u*(c*x a+d) := by ring
      _ = _ := by rw [eq,eq']; dsimp [par]; ring
  have result := graph_pair f g e c d cp (fun _ => rfl) gx (by
    intro u h
    change w u = -1 ∨ w u=1 at h
    rcases h with l|r
    · have U := wm.injOn u.property ha (l.trans wa.symm)
      change K.curve u = edge _ _ (par u)
      simp [par,l,U,edge,wa]
    · have U := wm.injOn u.property hb (r.trans wb.symm)
      change K.curve u = edge _ _ (par u)
      simp [par,r,U,edge,wb]) (by
    intro u l r
    change -1<w u at l; change w u<1 at r
    have ia : a<u.val := lt_of_le_of_ne u.property.1 (fun eq => by rw [←eq,wa] at l; exact (lt_irrefl _ l))
    have ib : u.val<b := lt_of_le_of_ne u.property.2 (fun eq => by rw [eq,wb] at r; exact (lt_irrefl _ r))
    exact apart u ⟨ia,ib⟩ _ (pv u) (by have H := gx u; change c*g u 0+d=c*x u+d at H; change x u=g u 0; linarith [mul_left_cancel₀ cp.ne' (add_right_cancel H)]))
  have images : range g = edge (K.curve b) (K.curve a) '' Icc 0 1 := by
    ext y; constructor
    · rintro ⟨u,rfl⟩; exact ⟨_,pv u,rfl⟩
    · rintro ⟨s,⟨ls,rs⟩,rfl⟩
      obtain ⟨u,hu⟩ := sur ⟨1-2*s,by change -1 ≤ 1-2*s ∧ 1-2*s ≤ 1; constructor <;> linarith⟩
      have H := congrArg Subtype.val hu
      change w u=1-2*s at H
      exact ⟨u,congrArg (edge (K.curve b) (K.curve a)) (show par u=s by unfold par; rw [H]; ring)⟩
  rwa [images,show range f = K.curve '' Icc a b from Set.range_restrict _ _] at result
end Trefoil.Cap
