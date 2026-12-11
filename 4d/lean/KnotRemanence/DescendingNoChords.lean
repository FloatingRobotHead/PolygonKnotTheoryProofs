module

public import KnotRemanence.DescendingLiftIsotopy

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

def horizontalShift (u v : ℝ → ℝ) (p : PullSpace) : PullSpace :=
  pullPoint (p 0 + u (p 2)) (p 1 + v (p 2)) (p 2)

theorem horizontalShift_continuous {T : Type*} [TopologicalSpace T]
    (u v : T → ℝ) (p : T → PullSpace) (hu : Continuous u) (hv : Continuous v)
    (hp : Continuous p) :
    Continuous (fun t => pullPoint (p t 0 + u t) (p t 1 + v t) (p t 2)) := by
  have h (i : Fin 3) : Continuous (fun t => p t i) := (continuous_apply i).comp hp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (h 0).add hu
  · exact (h 1).add hv
  · exact h 2

theorem horizontalShift_inverse (u v : ℝ → ℝ) (p : PullSpace) :
    horizontalShift (fun z => -u z) (fun z => -v z) (horizontalShift u v p) = p := by
  change pullPoint (p 0+u (p 2)+ -u (p 2)) (p 1+v (p 2)+ -v (p 2)) (p 2) = _
  rw [add_neg_cancel_right,add_neg_cancel_right]
  exact pullPoint_of_pullProjection p

def horizontalShiftHomeomorph (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    PullSpace ≃ₜ PullSpace where
  toFun := horizontalShift u v
  invFun := horizontalShift (fun z => -u z) (fun z => -v z)
  left_inv := horizontalShift_inverse u v
  right_inv p := by simpa using horizontalShift_inverse (fun z => -u z) (fun z => -v z) p
  continuous_toFun := horizontalShift_continuous _ _ _
    (hu.comp (continuous_apply 2)) (hv.comp (continuous_apply 2)) continuous_id
  continuous_invFun := horizontalShift_continuous _ _ _
    (hu.neg.comp (continuous_apply 2)) (hv.neg.comp (continuous_apply 2)) continuous_id

def horizontalShiftIsotopy (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    AmbientIsotopy PullSpace where
  homeomorph t := horizontalShiftHomeomorph (fun z => (t:ℝ)*u z) (fun z => (t:ℝ)*v z)
    (hu.const_mul _) (hv.const_mul _)
  continuous := by
    have ht : Continuous (fun p : unitInterval × PullSpace => (p.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun p : unitInterval × PullSpace => p.2 2) :=
      (continuous_apply 2).comp continuous_snd
    exact horizontalShift_continuous _ _ _ (ht.mul (hu.comp hz)) (ht.mul (hv.comp hz))
      continuous_snd
  continuous_symm := by
    have ht : Continuous (fun p : unitInterval × PullSpace => (p.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun p : unitInterval × PullSpace => p.2 2) :=
      (continuous_apply 2).comp continuous_snd
    exact horizontalShift_continuous _ _ _ (ht.mul (hu.comp hz)).neg (ht.mul (hv.comp hz)).neg
      continuous_snd
  start := by
    apply Homeomorph.ext
    intro p
    change pullPoint (p 0+0*u (p 2)) (p 1+0*v (p 2)) (p 2) = _
    rw [zero_mul,zero_mul,add_zero,add_zero]
    exact pullPoint_of_pullProjection p

theorem descending_graphs_ambientRelated (p q : ℝ → ProjectionPlane)
    (hp : Continuous p) (hq : Continuous q) :
    AmbientRelated (fun t => pullPoint (p t).1 (p t).2 (-t))
      (fun t => pullPoint (q t).1 (q t).2 (-t)) := by
  let dx (z : ℝ) := (q (-z)).1-(p (-z)).1
  let dy (z : ℝ) := (q (-z)).2-(p (-z)).2
  have hx : Continuous dx := ((hq.comp continuous_neg).fst.sub (hp.comp continuous_neg).fst)
  have hy : Continuous dy := ((hq.comp continuous_neg).snd.sub (hp.comp continuous_neg).snd)
  refine ⟨horizontalShiftIsotopy dx dy hx hy,fun t => ?_⟩
  change pullPoint ((p t).1+1*dx (-t)) ((p t).2+1*dy (-t)) (-t) = _
  simp [dx,dy,add_sub_cancel]

theorem PlanarPairedCurve.neg_height_compatible {J : Type*} (C : PlanarPairedCurve J) :
    C.CompatibleHeights (fun _ => false) (fun t => -t) := by
  intro j
  simp [C.ordered_endpoints]

/-- GPV's descending classification when the signed chord part is empty.
The two planar projections and their ordinary crossings can differ. -/
theorem no_chord_descending_ambientRelated {A B : Type*} [Finite A] [Finite B]
    (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B)
    (hP : IsClosedMap P.curve) (hQ : IsClosedMap Q.curve)
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hpu : P.CompatibleHeights (fun _ => false) u)
    (hqv : Q.CompatibleHeights (fun _ => false) v) :
    AmbientRelated (fun s => pullPoint (P.curve s).1 (P.curve s).2 (u s))
      (fun s => pullPoint (Q.curve s).1 (Q.curve s).2 (v s)) := by
  exact ambientRelated_trans
    (P.ambientRelated_heights hP _ _ _ hu continuous_neg hpu P.neg_height_compatible)
    (ambientRelated_trans (descending_graphs_ambientRelated P.curve Q.curve P.continuous Q.continuous)
      (ambientRelated_symm (Q.ambientRelated_heights hQ _ _ _ hv continuous_neg hqv Q.neg_height_compatible)))

/-- The chord-free representative with an empty list of ordinary crossings. -/
def straightLongProjection : PlanarPairedCurve Empty where
  curve t := (t,0)
  continuous := continuous_id.prodMk continuous_const
  endpoints i := Empty.elim i.1
  injective_endpoints i := Empty.elim i.1
  ordered_endpoints j := j.elim
  paired j := j.elim
  complete x y h he := (h (congrArg Prod.fst he)).elim

theorem no_chord_descending_ambientRelated_line {A : Type*} [Finite A]
    (P : PlanarPairedCurve A) (hP : IsClosedMap P.curve)
    (u : ℝ → ℝ) (hu : Continuous u) (hpu : P.CompatibleHeights (fun _ => false) u) :
    AmbientRelated (fun s => pullPoint (P.curve s).1 (P.curve s).2 (u s))
      (fun s => pullPoint s 0 0) := by
  exact no_chord_descending_ambientRelated P straightLongProjection hP
    (planarProjection_closed_of_standard_tails _ straightLongProjection.continuous 0 (fun _ _ => rfl))
    u (fun _ => 0) hu continuous_const hpu (fun j => j.elim)

end
end KnotRemanence
