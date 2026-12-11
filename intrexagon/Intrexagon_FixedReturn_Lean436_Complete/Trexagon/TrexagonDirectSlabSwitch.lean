import TrexagonCompat
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace Trefoil.DirectSlab
open Set
noncomputable section
abbrev Cylinder := ℝ × ℂ

def strand {l r : ℝ} (z : C(Icc l r,ℂ)) : Set Cylinder :=
  range (fun v : Icc l r => (v.val,z v))

theorem switch_graphs {l r : ℝ} (lr : l≤r)
    (p z₀ z₁ : C(Icc l r,ℂ))
    (nz₀ : ∀ v, z₀ v ≠ p v) (nz₁ : ∀ v, z₁ v ≠ p v)
    (left : z₀ ⟨l,le_rfl,lr⟩ = z₁ ⟨l,le_rfl,lr⟩)
    (right : z₀ ⟨r,lr,le_rfl⟩ = z₁ ⟨r,lr,le_rfl⟩)
    (outside : Set Cylinder) (out : ∀ x∈outside, x.1 ∉ Ioo l r) :
    ∃ H : Icc (0:ℝ) 1 → Cylinder ≃ₜ Cylinder,
      Continuous (fun a : Icc (0:ℝ) 1 × Cylinder => H a.1 a.2) ∧
      Continuous (fun a : Icc (0:ℝ) 1 × Cylinder => (H a.1).symm a.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, x∈strand p → H t x=x) ∧ (∀ x∈outside, H 1 x=x) ∧
      H 1 '' (outside ∪ strand p ∪ strand z₀) = outside ∪ strand p ∪ strand z₁ := by
  let clip := projIcc l r lr
  have cc : Continuous clip := continuous_projIcc
  let center (v : ℝ) := p (clip v)
  let m (v : ℝ) := (z₁ (clip v)-center v)/(z₀ (clip v)-center v)
  have den (v) : z₀ (clip v)-center v ≠ 0 := sub_ne_zero.mpr (nz₀ _)
  have num (v) : z₁ (clip v)-center v ≠ 0 := sub_ne_zero.mpr (nz₁ _)
  have cm : Continuous m := ((z₁.continuous.comp cc).sub (p.continuous.comp cc)).div
    ((z₀.continuous.comp cc).sub (p.continuous.comp cc)) den
  have nonzero (v) : m v ≠ 0 := div_ne_zero (num v) (den v)
  have valueLeft (v) (hv : v≤l) : m v=1 := by
    have cl : clip v=⟨l,le_rfl,lr⟩ := projIcc_of_le_left lr hv
    dsimp only [m,center]
    rw [cl,←left,div_self (sub_ne_zero.mpr (nz₀ _))]
  have valueRight (v) (hv : r≤v) : m v=1 := by
    have cl : clip v=⟨r,lr,le_rfl⟩ := projIcc_of_right_le lr hv
    dsimp only [m,center]
    rw [cl,←right,div_self (sub_ne_zero.mpr (nz₀ _))]
  let gain (t : Icc (0:ℝ) 1) (v : ℝ) := m (l+t.val*(v-l))
  let f (t : Icc (0:ℝ) 1) (x : Cylinder) : Cylinder :=
    (x.1,center x.1+gain t x.1*(x.2-center x.1))
  let undo (t : Icc (0:ℝ) 1) (x : Cylinder) : Cylinder :=
    (x.1,center x.1+(gain t x.1)⁻¹*(x.2-center x.1))
  have ng (t v) : gain t v≠0 := nonzero _
  have cg : Continuous (fun a : Icc (0:ℝ) 1 × Cylinder => gain a.1 a.2.1) := by
    apply cm.comp
    fun_prop
  have cp : Continuous (fun a : Icc (0:ℝ) 1 × Cylinder => center a.2.1) :=
    ((p.continuous.comp cc).comp continuous_fst).comp continuous_snd
  have cf : Continuous (fun a : Icc (0:ℝ) 1 × Cylinder => f a.1 a.2) := by
    exact (continuous_fst.comp continuous_snd).prodMk (cp.add (cg.mul ((continuous_snd.comp continuous_snd).sub cp)))
  have ci : Continuous (fun a : Icc (0:ℝ) 1 × Cylinder => undo a.1 a.2) := by
    exact (continuous_fst.comp continuous_snd).prodMk
      (cp.add ((cg.inv₀ (fun a => ng a.1 a.2.1)).mul ((continuous_snd.comp continuous_snd).sub cp)))
  let H (t : Icc (0:ℝ) 1) : Cylinder ≃ₜ Cylinder := {
    toFun := f t
    invFun := undo t
    left_inv := by intro x; rcases x with ⟨h,z⟩; simp [f,undo,ng]
    right_inv := by intro x; rcases x with ⟨h,z⟩; simp [f,undo,ng]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  have beginGain (v) : gain 0 v=1 := by simpa [gain] using! valueLeft l le_rfl
  have endGain (v) : gain 1 v=m v := by simp [gain]
  have fixesReturn (t x) (hx : x∈strand p) : H t x=x := by
    obtain ⟨v,rfl⟩ := hx
    change f t _=_
    simp [f,center,clip,projIcc_of_mem lr v.property]
  have fixesOutside (x) (hx : x∈outside) : H 1 x=x := by
    have extreme : x.1≤l ∨ r≤x.1 := by
      by_cases h : l<x.1
      · exact Or.inr (le_of_not_gt fun h' => out x hx ⟨h,h'⟩)
      · exact Or.inl (le_of_not_gt h)
    have unit := extreme.elim (valueLeft _) (valueRight _)
    change f 1 x=x
    simp [f,endGain,unit]
  have switches (v : Icc l r) : H 1 (v.val,z₀ v)=(v.val,z₁ v) := by
    change f 1 _=_
    apply congrArg (fun w : ℂ => ((v:ℝ),w))
    change center v+gain 1 v*(z₀ v-center v)=z₁ v
    rw [endGain]
    simp [center,m,clip,projIcc_of_mem lr v.property,sub_ne_zero.mpr (nz₀ v)]
  refine ⟨H,cf,ci,?_,fixesReturn,fixesOutside,?_⟩
  · intro x
    change f 0 x=x
    simp [f,beginGain]
  · have img (V : Set Cylinder) (fixed : ∀ x∈V, H 1 x=x) : H 1 '' V=V := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa only [fixed x hx] using! hx
      · intro hy
        exact ⟨y,hy,fixed y hy⟩
    rw [image_union,image_union,img outside fixesOutside,img (strand p) (fixesReturn 1)]
    congr 1
    ext y
    constructor
    · rintro ⟨x,⟨v,rfl⟩,rfl⟩
      exact ⟨v,(switches v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨(v.val,z₀ v),⟨v,rfl⟩,switches v⟩

end
end Trefoil.DirectSlab
