import TrexagonCompat
import StationaryConeBridge
import Trefoil.ConeWitness
import StandardTorusIdentification

namespace Trefoil.Cone
open Set OneHole.Extraction.SideDiagram

noncomputable section

open private bridge bridge_general from StationaryConeBridge

private noncomputable def reflectY (v : Space) : Space := !₂[v 0, -v 1, v 2]

private theorem continuous_reflectY : Continuous reflectY := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  fin_cases k <;> simp [reflectY, Function.comp_def] <;> fun_prop

private noncomputable def reflection : Space ≃ₜ Space where
  toFun := reflectY
  invFun := reflectY
  left_inv x := by ext i; fin_cases i <;> simp [reflectY]
  right_inv x := by ext i; fin_cases i <;> simp [reflectY]
  continuous_toFun := continuous_reflectY
  continuous_invFun := continuous_reflectY

private theorem reflect_isotopy {S T : Set Space} (h : AmbientIsotopic S T) :
    AmbientIsotopic (reflectY '' S) (reflectY '' T) := by
  obtain ⟨H, cf, ci, start, stop⟩ := h
  let J (t : Time) := (reflection.symm.trans (H t)).trans reflection
  refine ⟨J, reflection.continuous.comp (cf.comp
    (continuous_fst.prodMk (reflection.symm.continuous.comp continuous_snd))),
    reflection.continuous.comp (ci.comp
    (continuous_fst.prodMk (reflection.symm.continuous.comp continuous_snd))), ?_, ?_⟩
  · intro x
    change reflection (H _ (reflection.symm x)) = x
    rw [start, reflection.apply_symm_apply]
  · rw [← stop, image_image, image_image]
    apply image_congr
    intro x _
    change reflection (H _ (reflection.symm (reflection x))) = reflection (H _ x)
    rw [reflection.symm_apply_apply]

private theorem reflect_standard : AmbientIsotopic (reflectY '' range (polygonMap standardVertices))
    (torusTrefoil false) := by
  have h := reflect_isotopy standard_is_mirror_trefoil
  have same : reflectY '' torusTrefoil true = torusTrefoil false := by
    rw [torusTrefoil, ← range_comp, torusTrefoil]
    ext x
    constructor <;> rintro ⟨s, rfl⟩ <;> refine ⟨-s, ?_⟩ <;> ext i <;>
      fin_cases i <;> simp [reflectY, Function.comp_def]
  rwa [same] at h

theorem outer_one_is_torus_trefoil :
    AmbientIsotopic (range (polygonMap (toSpace ∘ outer₁ 1))) (torusTrefoil false) := by
  let v (r : Time) := bridge (1-r.val) r.val
  have gp (r : Time) : GeneralPosition (v r) := by
    apply bridge_general (sub_nonneg.mpr r.property.2) r.property.1
    by_cases e : r.val = 0
    · left; rw [e]; norm_num
    · exact Or.inr (lt_of_le_of_ne r.property.1 (Ne.symm e))
  have cont : Continuous (fun r : Time => toSpace ∘ v r) := by
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [v, bridge, toSpace, Function.comp_def] <;> fun_prop
  have path := hexagon_family v gp cont 0 1
  have start : v 0 = outer₁ 1 := by
    funext i; fin_cases i <;> norm_num [v, bridge, outer₁]
  have stop : toSpace ∘ v 1 = fun i => reflectY (standardVertices (-i)) := by
    funext i; ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [v, bridge, toSpace, reflectY, standardVertices, vertices, standardShape,
        Fin.neg_def, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  rw [start, stop] at path
  change AmbientIsotopic _
    (range (polygonMap (fun i => (reflectY ∘ standardVertices) (-i)))) at path
  rw [polygon_range_reverse] at path
  have image_eq : range (polygonMap (reflectY ∘ standardVertices)) =
      reflectY '' range (polygonMap standardVertices) := by
    rw [← range_comp]
    apply congrArg range
    funext p; ext j
    fin_cases j <;>
      simp [polygonMap, edge, reflectY, Function.comp_def, PiLp.add_apply, PiLp.smul_apply] <;> ring
  change AmbientIsotopic _ (range (polygonMap (reflectY ∘ standardVertices))) at path
  exact path.trans (image_eq.symm ▸ reflect_standard)

theorem matchesCone_is_torus_trefoil {v : Fin 6 → Point} (h : MatchesCone v) :
    AmbientIsotopic (range (polygonMap (toSpace ∘ v))) (torusTrefoil false) :=
  h.model.2.trans outer_one_is_torus_trefoil

noncomputable def flipY (m : Bool) (v : Point) : Point := if m then (v.1,-v.2.1,v.2.2) else v

theorem flipY_target {v : Fin 6 → Point} (g : GeneralPosition v)
    (type : AmbientIsotopic (range (polygonMap (toSpace ∘ v))) (torusTrefoil false))
    (m : Bool) : GeneralPosition (flipY m ∘ v) ∧
      ∃ n, AmbientIsotopic (range (polygonMap (toSpace ∘ flipY m ∘ v))) (torusTrefoil n) := by
  cases m
  · exact ⟨g,false,type⟩
  have vol (a b c d : Point) :
      orient (flipY true a) (flipY true b) (flipY true c) (flipY true d) = -orient a b c d := by
    simp [flipY,orient]; ring
  constructor
  · rcases g with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
    constructor <;> simp only [Function.comp_apply,vol,neg_ne_zero] <;> assumption
  · refine ⟨true,?_⟩
    have h := reflect_isotopy type
    have torus : reflectY '' torusTrefoil false=torusTrefoil true := by
      rw [torusTrefoil, ← range_comp, torusTrefoil]
      ext x
      constructor <;> rintro ⟨s, rfl⟩ <;> refine ⟨-s, ?_⟩ <;> ext i <;>
        fin_cases i <;> simp [reflectY,Function.comp_def]
    have poly : reflectY '' range (polygonMap (toSpace ∘ v)) =
        range (polygonMap (toSpace ∘ flipY true ∘ v)) := by
      rw [←range_comp]
      apply congrArg range
      funext p; ext j
      fin_cases j <;> simp [reflectY,flipY,toSpace,polygonMap,edge,PiLp.add_apply,PiLp.smul_apply,Function.comp_def] <;> ring
    rwa [torus,poly] at h

end
end Trefoil.Cone
