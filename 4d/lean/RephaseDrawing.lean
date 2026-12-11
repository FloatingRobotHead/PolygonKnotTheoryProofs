import ActualPullShadow
import CornerRelabeling
import OrientedCut
namespace KnotRemanence.Oriented.PullValue
open Set Filter Topology EdgeStrip.Selected Progress BackwardValue
open scoped ContDiff
noncomputable section
variable {n : ℕ}
private theorem move_time {x y : ℝ} (δ : ℝ) (h : TimeEq x y) : TimeEq (x+δ) (y+δ) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by linarith⟩

private theorem unshift (δ x : ℝ) : TimeEq x (Int.fract (x+δ)-δ) := by
  obtain ⟨m,hm⟩ := timeEq_fract (x+δ)
  exact ⟨m,by linarith⟩

private theorem unitFract (x : ℝ) : Int.fract x ∈ Ico (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

/-- Rotate the parameter circle, with one representative of every visit in [0,1). -/
def shiftedShadow (S : OneHole.PeriodicShadow n) (δ : ℝ) : OneHole.PeriodicShadow n where
  curve t := S.curve (t-δ)
  periodic t := by simpa [add_sub_right_comm] using S.periodic (t-δ)
  smooth := S.smooth.comp (contDiff_id.sub contDiff_const)
  regular t := by rw [deriv_comp_sub_const]; exact S.regular _
  visit q := Int.fract (S.visit q+δ)
  inPeriod q := unitFract _
  distinct := by
    intro i j eq
    obtain ⟨m,hm⟩ := Int.fract_eq_fract.mp eq
    apply S.distinct
    apply timeEq_same (S.inPeriod _) (S.inPeriod _)
    exact ⟨-m,by push_cast; linarith⟩
  pair j := by
    change S.curve _ = S.curve _
    rw [←timeEq_apply S.periodic (unshift δ (S.visit (j,false))),
      ←timeEq_apply S.periodic (unshift δ (S.visit (j,true))),S.pair]
  transverse j := by
    simp only [deriv_comp_sub_const]
    simpa only [←timeEq_deriv S.periodic (unshift δ (S.visit (j,false))),
      ←timeEq_deriv S.periodic (unshift δ (S.visit (j,true)))] using S.transverse j
  complete := by
    intro s hs t ht ne eq
    have old (x : ℝ) : S.curve (Int.fract (x-δ)) = S.curve (x-δ) :=
      (timeEq_apply S.periodic (timeEq_fract _)).symm
    have lift {x u : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hit : Int.fract (x-δ) = u) :
        x = Int.fract (u+δ) := by
      have e := move_time δ (timeEq_fract (x-δ))
      rw [hit,sub_add_cancel] at e
      exact timeEq_same hx (unitFract _) (timeEq_trans e (timeEq_fract _))
    have sep : Int.fract (s-δ) ≠ Int.fract (t-δ) := by
      intro hh
      exact ne ((lift hs hh).trans (lift ht rfl).symm)
    obtain ⟨j,b,h₁,h₂⟩ := S.complete _ (unitFract _) _ (unitFract _) sep ((old s).trans (eq.trans (old t).symm))
    exact ⟨j,b,lift hs h₁,lift ht h₂⟩

theorem shiftedShadow_det (S : OneHole.PeriodicShadow n) (δ : ℝ) (j : Fin n) :
    detBit (shiftedShadow S δ) j = detBit S j := by
  change decide (0 < pullPlaneDet (deriv (fun t => S.curve (t-δ)) _) (deriv (fun t => S.curve (t-δ)) _)) = _
  simp only [deriv_comp_sub_const]
  change decide (0 < pullPlaneDet (deriv S.curve (Int.fract (S.visit (j,false)+δ)-δ)) (deriv S.curve (Int.fract (S.visit (j,true)+δ)-δ))) = _
  rw [←timeEq_deriv S.periodic (unshift δ (S.visit (j,false))),
      ←timeEq_deriv S.periodic (unshift δ (S.visit (j,true)))]
  rfl

theorem shifted_lift_type (S : OneHole.PeriodicShadow n) (δ : ℝ) (b : Fin n → Bool) :
    SameOrientedType (closedSource 1 0 (S.lift b)) (closedSource 1 0 ((shiftedShadow S δ).lift b)) := by
  let h := OneHole.periodicVisitHeight S.visit (OneHole.PeriodicShadow.values b)
  have hp : Function.Periodic h 1 := OneHole.periodicVisitHeight_periodic _ _
  let k := fun t : ℝ => h (t-δ)
  let U := shiftedShadow S δ
  have fit : fits U b k := by
    intro j
    change if b j then h (Int.fract (S.visit (j,true)+δ)-δ) < h (Int.fract (S.visit (j,false)+δ)-δ) else _
    rw [←timeEq_apply hp (unshift δ (S.visit (j,true))),
        ←timeEq_apply hp (unshift δ (S.visit (j,false)))]
    change if b j then h (S.visit (j,true)) < h (S.visit (j,false)) else h (Int.fract (S.visit (j,false)+δ)-δ) < h (Int.fract (S.visit (j,true)+δ)-δ)
    simp only [←timeEq_apply hp (unshift δ (S.visit (j,true))),←timeEq_apply hp (unshift δ (S.visit (j,false)))]
    cases h' : b j <;> simp [h,OneHole.periodicVisitHeight_at _ _ S.inPeriod S.distinct,OneHole.PeriodicShadow.values,h']
  have hc : Continuous k := (OneHole.periodicVisitHeight_smooth S.visit _).continuous.comp (continuous_id.sub continuous_const)
  have pk : Function.Periodic k 1 := fun t => by simpa [k,add_sub_right_comm] using hp (t-δ)
  have ambient := canonical_height U b k hc pk fit
  apply same_trans _ (same_of_ambient ambient)
  let e := Homeomorph.addLeft (δ : AddCircle (1:ℝ))
  refine ⟨e,⟨fun t => δ+t,fun _ _ h => add_lt_add_right h _,fun _ => (add_assoc ..).symm,
    fun _ => (AddCircle.coe_add ..).symm⟩,?_⟩
  have ps : Function.Periodic (xyz U k) 1 := by
    intro t
    simp only [xyz,U.periodic t,pk t]
  have eq : closedSource 1 0 (S.lift b) = (closedSource 1 0 (xyz U k)) ∘ e := by
    funext x
    let t := (AddCircle.equivIco (1:ℝ) 0 x).val
    have ex : (t : AddCircle (1:ℝ)) = x := AddCircle.coe_equivIco
    change S.lift b t = closedSource 1 0 (xyz U k) ((δ : AddCircle (1:ℝ))+x)
    rw [←ex,←AddCircle.coe_add,closedSource_periodic_coe _ ps]
    change pullPoint (S.curve t).1 (S.curve t).2 (h t) = pullPoint (S.curve (_-δ)).1 (S.curve (_-δ)).2 (h (_-δ))
    rw [add_sub_cancel_left]
  rw [←eq]; exact ambientRelated_refl _

/-- Rechoose the base time inside the crossing-free gap preceding all visits.
This keeps the same linear word, all its signs and all its oriented resolutions. -/
theorem interior_drawing {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg) :
    ∃ E : Drawing W sg, (∀ q, 0 < E.shadow.visit q) ∧
      ∀ p, SameOrientedType (D.corner p) (E.corner p) := by
  classical
  let bounds := insert (0:ℝ) (Finset.univ.image D.shadow.visit)
  have ne : bounds.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let m := bounds.max' ne
  have top : m<1 := by
    have hm := bounds.max'_mem ne
    rcases Finset.mem_insert.mp hm with eq | him
    · change bounds.max' ne < 1; rw [eq]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp him
      exact lt_of_eq_of_lt hi.symm (D.shadow.inPeriod i).2
  let δ := (1-m)/2
  have pos : 0<δ := by dsimp [δ]; linarith
  have inside (q) : D.shadow.visit q + δ ∈ Ico (0:ℝ) 1 := by
    have le : D.shadow.visit q ≤ m := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact ⟨add_nonneg (D.shadow.inPeriod q).1 pos.le,by dsimp [δ];linarith⟩
  let U := shiftedShadow D.shadow δ
  have clock (q) : U.visit q = D.shadow.visit q+δ := Int.fract_eq_self.mpr (inside q)
  let E : Drawing W sg := ⟨D.count,U,D.labels,
    ⟨fun i j e f => by simpa only [clock,add_lt_add_iff_right] using D.shows.order i j e f,
     fun i => by rw [show detBit U _ = _ from shiftedShadow_det D.shadow δ (D.labels i)];exact D.shows.sign i⟩⟩
  refine ⟨E,fun q => ?_,fun p => ?_⟩
  · change 0<U.visit q; rw [clock]; exact add_pos_of_nonneg_of_pos (D.shadow.inPeriod q).1 pos
  · have bitsEq : bits W sg U D.labels p = bits W sg D.shadow D.labels p := by
      funext j; simp only [bits,heightBits,rawBit,clock,add_lt_add_iff_right]
    change SameOrientedType (closedSource 1 0 (D.shadow.lift (bits W sg D.shadow D.labels p)))
      (closedSource 1 0 (U.lift (bits W sg U D.labels p)))
    rw [bitsEq]; exact shifted_lift_type _ _ _
#print axioms shifted_lift_type
#print axioms interior_drawing
end
end KnotRemanence.Oriented.PullValue
