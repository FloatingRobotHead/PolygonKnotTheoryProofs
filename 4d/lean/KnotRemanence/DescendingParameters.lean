module

public import KnotRemanence.DescendingLayerIsotopy
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

theorem layerAbscissa_inverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    layerAbscissa b a (layerAbscissa a b x) = x := by
  change layerAbscissa a b x + (a-b)*layerRamp b (layerAbscissa a b x) = x
  rw [layerAbscissa_preserves_ramp ha hb]
  unfold layerAbscissa
  ring

theorem layerAbscissa_continuous (a b : ℝ) (ha : 0 < a) :
    Continuous (layerAbscissa a b) :=
  continuous_id.add (continuous_layerDisplacement (fun _ => a) id (fun _ => b-a)
    continuous_const continuous_id continuous_const (fun _ h => (ha.ne' h).elim))

theorem layerAbscissa_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (layerAbscissa a b) := by
  intro x y hxy
  let l := min x (-1)
  let r := max y 0
  have hix : x ∈ Icc l r := ⟨min_le_left _ _,hxy.le.trans (le_max_left _ _)⟩
  have hiy : y ∈ Icc l r := ⟨(min_le_left _ _).trans hxy.le,le_max_left _ _⟩
  have hn : (-1 : ℝ) ∈ Icc l r := ⟨min_le_right _ _,(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_right _ _)⟩
  have hz : (0 : ℝ) ∈ Icc l r := ⟨hn.1.trans (by norm_num),le_max_right _ _⟩
  have hinj : Function.Injective (layerAbscissa a b) :=
    Function.LeftInverse.injective (layerAbscissa_inverse ha hb)
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (hix.1.trans hix.2)
    (layerAbscissa_continuous a b ha).continuousOn hinj.injOn with hm | hm
  · exact hm hix hiy hxy
  · have h := hm hn hz (by norm_num : (-1 : ℝ) < 0)
    simp [layerAbscissa,layerRamp_of_nonpos ha.le (by norm_num : (-1 : ℝ) ≤ 0),
      layerRamp_of_nonpos ha.le (le_rfl : (0 : ℝ) ≤ 0)] at h
    linarith

/-- Move a marked parameter to another, leaving parameters below a
common lower bound fixed. -/
def moveParameterAfter (c a b : ℝ) (ha : c < a) (hb : c < b) : ℝ ≃ₜ ℝ where
  toFun x := c + layerAbscissa (a-c) (b-c) (x-c)
  invFun x := c + layerAbscissa (b-c) (a-c) (x-c)
  left_inv x := by
    dsimp
    rw [add_sub_cancel_left,layerAbscissa_inverse (sub_pos.mpr ha) (sub_pos.mpr hb)]
    ring
  right_inv x := by
    dsimp
    rw [add_sub_cancel_left,layerAbscissa_inverse (sub_pos.mpr hb) (sub_pos.mpr ha)]
    ring
  continuous_toFun := continuous_const.add ((layerAbscissa_continuous _ _ (sub_pos.mpr ha)).comp
    (continuous_id.sub continuous_const))
  continuous_invFun := continuous_const.add ((layerAbscissa_continuous _ _ (sub_pos.mpr hb)).comp
    (continuous_id.sub continuous_const))

theorem moveParameterAfter_monotone {c a b : ℝ} (ha : c < a) (hb : c < b) :
    StrictMono (moveParameterAfter c a b ha hb) :=
  fun _ _ h => add_lt_add_right
    (layerAbscissa_strictMono (sub_pos.mpr ha) (sub_pos.mpr hb) (sub_lt_sub_right h c)) c

theorem moveParameterAfter_fixed {c a b : ℝ} (ha : c < a) (hb : c < b)
    {x : ℝ} (hx : x ≤ c) : moveParameterAfter c a b ha hb x = x := by
  change c + layerAbscissa _ _ _ = _
  simp [layerAbscissa,layerRamp_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr hx),
    add_sub_cancel]

theorem moveParameterAfter_at {c a b : ℝ} (ha : c < a) (hb : c < b) :
    moveParameterAfter c a b ha hb a = b := by
  change c + layerAbscissa _ _ _ = _
  rw [layerAbscissa,layerRamp_of_le (sub_pos.mpr ha) le_rfl]
  ring

/-- Finite marked parameter lists with the same order can always be
aligned by an increasing reparametrization of the real line. -/
theorem exists_ordered_parameter_alignment {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    ∃ e : ℝ ≃ₜ ℝ, StrictMono e ∧ ∀ i, e (x i) = y i := by
  induction n with
  | zero => exact ⟨Homeomorph.refl ℝ,fun _ _ h => h,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,he,hmatch⟩ := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      (hx.comp Fin.strictMono_castSucc) (hy.comp Fin.strictMono_castSucc)
    let a := e (x (Fin.last n))
    let b := y (Fin.last n)
    have hanchor : ∃ c : ℝ, c < a ∧ c < b ∧ ∀ i : Fin n, y i.castSucc ≤ c := by
      cases n with
      | zero =>
        exact ⟨min a b - 1,by linarith [min_le_left a b],by linarith [min_le_right a b],fun i => Fin.elim0 i⟩
      | succ n =>
        let j : Fin (n+1) := Fin.last n
        have hlast : j.castSucc < Fin.last (n+1) := Fin.castSucc_lt_last j
        refine ⟨y j.castSucc,?_,hy hlast,fun i => ?_⟩
        · change y j.castSucc < e (x (Fin.last (n+1)))
          have hm : e (x j.castSucc) = y j.castSucc := hmatch j
          rw [← hm]
          exact he (hx hlast)
        · exact hy.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))
    obtain ⟨c,hca,hcb,hc⟩ := hanchor
    let f := moveParameterAfter c a b hca hcb
    refine ⟨e.trans f,(moveParameterAfter_monotone hca hcb).comp he,fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact moveParameterAfter_at hca hcb
    · change f (e (x j.castSucc)) = y j.castSucc
      have hm : e (x j.castSucc) = y j.castSucc := hmatch j
      rw [hm]
      exact moveParameterAfter_fixed hca hcb (hc j)

/-- The same parameter alignment expressed on an arbitrary finite label
set, with its traversal order given by the first parameter assignment. -/
theorem exists_finite_parameter_alignment {J : Type*} [Finite J]
    (x y : J → ℝ) (hx : Function.Injective x)
    (ho : ∀ i j, x i < x j → y i < y j) :
    ∃ e : ℝ ≃ₜ ℝ, StrictMono e ∧ ∀ i, e (x i) = y i := by
  classical
  letI : Fintype J := Fintype.ofFinite _
  let S := Finset.univ.image x
  let g₀ : J → S := fun i => ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have hg : Function.Bijective g₀ := by
    refine ⟨fun _ _ h => hx (congrArg Subtype.val h),?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hz
    exact ⟨i,Subtype.ext he⟩
  let g := Equiv.ofBijective g₀ hg
  let E := S.orderIsoOfFin rfl
  let X : Fin S.card → ℝ := fun i => (E i).val
  let Y : Fin S.card → ℝ := fun i => y (g.symm (E i))
  have hh (z : S) : x (g.symm z) = z.val :=
    congrArg Subtype.val (g.apply_symm_apply z)
  have hX : StrictMono X := fun _ _ hir => E.strictMono hir
  have hY : StrictMono Y := by
    intro i j h
    apply ho
    rw [hh,hh]
    exact hX h
  obtain ⟨e,he,hem⟩ := exists_ordered_parameter_alignment X Y hX hY
  refine ⟨e,he,fun i => ?_⟩
  have hh' := hem (E.symm (g i))
  change e (E (E.symm (g i))).val = y (g.symm (E (E.symm (g i)))) at hh'
  rw [E.apply_symm_apply,g.symm_apply_apply] at hh'
  exact hh'

end
end KnotRemanence
