import TrexagonCompat
import Trefoil.Stability

namespace Trefoil
open Set Filter Cone
open scoped Topology

structure Magnification where
  scale : Fin 3 → ℝ
  positive : ∀ i, 0 < scale i
  offset : Space
  shear : ℝ

namespace Magnification
private def factor (A : Magnification) (t : Time) (i : Fin 3) : ℝ := 1-t.val+t.val*A.scale i

private theorem factor_pos (A : Magnification) (t : Time) (i : Fin 3) : 0 < A.factor t i := by
  by_cases e : t.val = 0
  · simp [factor,e]
  · dsimp [factor]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm e)) (A.positive i))

private def forward (A : Magnification) (t : Time) (x : Space) : Space :=
  !₂[A.factor t 0*x 0 + t.val*A.offset 0, A.factor t 1*x 1 + t.val*A.offset 1,
    A.factor t 2*x 2 + t.val*A.shear*x 0 + t.val*A.offset 2]

private noncomputable def back (A : Magnification) (t : Time) (y : Space) : Space :=
  let x₀ := (y 0-t.val*A.offset 0)/A.factor t 0
  !₂[x₀, (y 1-t.val*A.offset 1)/A.factor t 1,
    (y 2-t.val*A.offset 2-t.val*A.shear*x₀)/A.factor t 2]

private theorem continuous_forward (A : Magnification) : Continuous fun z : Time × Space => A.forward z.1 z.2 := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  fin_cases k <;> simp [forward,factor,Function.comp_def] <;> fun_prop

private theorem continuous_back (A : Magnification) : Continuous fun z : Time × Space => A.back z.1 z.2 := by
  have ne (i : Fin 3) (z : Time × Space) : A.factor z.1 i ≠ 0 := (A.factor_pos _ _).ne'
  have cf (i : Fin 3) : Continuous fun z : Time × Space => A.factor z.1 i := by dsimp [factor]; fun_prop
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  fin_cases k <;> simp [back,Function.comp_def] <;> fun_prop (disch := exact ne _)

private noncomputable def moving (A : Magnification) (t : Time) : Space ≃ₜ Space where
  toFun := A.forward t
  invFun := A.back t
  left_inv x := by
    ext k
    fin_cases k <;> simp [back,forward] <;>
      field_simp [(A.factor_pos t 0).ne',(A.factor_pos t 1).ne',(A.factor_pos t 2).ne']
    all_goals ring
  right_inv y := by
    ext k
    fin_cases k <;> simp [back,forward] <;>
      field_simp [(A.factor_pos t 0).ne',(A.factor_pos t 1).ne',(A.factor_pos t 2).ne']
    all_goals ring
  continuous_toFun := A.continuous_forward.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := A.continuous_back.comp (continuous_const.prodMk continuous_id)

def map (A : Magnification) (x : Space) : Space :=
  !₂[A.scale 0*x 0+A.offset 0, A.scale 1*x 1+A.offset 1,
     A.scale 2*x 2+A.shear*x 0+A.offset 2]

theorem transport (A : Magnification) (S : Set Space) : AmbientIsotopic S (A.map '' S) := by
  refine ⟨A.moving,A.continuous_forward,A.continuous_back,?_,?_⟩
  · intro x
    change A.forward _ x = x
    ext k; fin_cases k <;> simp [forward,factor]
  · apply congrArg (fun f : Space → Space => f '' S)
    funext x
    change A.forward _ x = A.map x
    ext k; fin_cases k <;> simp [forward,factor,map]

theorem map_polygon (A : Magnification) (w : Fin 6 → Space) (q) :
    A.map (polygonMap w q) = polygonMap (A.map ∘ w) q := by
  ext k
  fin_cases k <;> simp [map,polygonMap,edge,Function.comp_def] <;> ring

theorem polygon_transport (A : Magnification) (w : Fin 6 → Space) :
    AmbientIsotopic (range (polygonMap w)) (range (polygonMap (A.map ∘ w))) := by
  have h := A.transport (range (polygonMap w))
  rw [←range_comp] at h
  have eq : A.map ∘ polygonMap w = polygonMap (A.map ∘ w) := funext (A.map_polygon w)
  rwa [eq] at h

end Magnification

theorem source_of_magnified_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (K : AnalyticKnot) {v : Fin 6 → Point} (g : GeneralPosition v)
    (t : ι → Fin 6 → ℝ) (A : ι → Magnification)
    (ordered : ∀ᶠ n in l, StrictMono (t n)) (inTurn : ∀ᶠ n in l, ∀ i, t n i ∈ Ico 0 1)
    (converges : Tendsto (fun n => (A n).map ∘ K.curve ∘ t n) l (𝓝 (toSpace ∘ v)))
    {m : Bool} (model : AmbientIsotopic (range (polygonMap (toSpace ∘ v))) (torusTrefoil m)) :
    HasTrefoilHexagon K := by
  obtain ⟨n,hn,ht,hemb,his⟩ := (ordered.and (inTurn.and (converges.eventually (hexagon_stability g)))).exists
  refine ⟨t n,hn,ht,?_,m,((A n).polygon_transport _).trans (his.symm.trans model)⟩
  intro a b h
  apply hemb
  exact ((A n).map_polygon _ a).symm.trans ((congrArg (A n).map h).trans ((A n).map_polygon _ b))

end Trefoil
