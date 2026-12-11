import OrientedRemanenceCore
import ClosedDiagramFaces
namespace KnotRemanence.Oriented.EndpointAudit
open Set Topology
open scoped ContDiff
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Use the oriented invariant on the positively traversed canonical resolution of each
marked smooth regular knot diagram. Other over/under choices stay fixed. -/
def DiagramOrder {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  ∀ (n : ℕ) (S : OneHole.PeriodicShadow n) (mark : Fin (d+1) ↪ Fin n) (background : Cube n),
    altSum (d+1) (fun b =>
      v (closedSource 1 0 (S.lift (OneHole.PeriodicShadow.faceBits mark b background)))) = 0

/-- Replacing the default crossing signs on an independently chosen set of
axes can only change the overall sign of the alternating sum. -/
theorem altSum_flip_signs {G : Type*} [AddCommGroup G] (m : ℕ) (mask : Cube m) :
    ∃ sign : Bool, ∀ f : Cube m → G,
      altSum m (fun x => f (fun i => Bool.xor (x i) (mask i))) =
        (if sign then -altSum m f else altSum m f) := by
  induction m with
  | zero =>
    refine ⟨false,fun f => ?_⟩
    change f _ = f _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨sign,hs⟩ := ih (fun i => mask i.succ)
    refine ⟨Bool.xor sign (mask 0),fun f => ?_⟩
    have face (b : Bool) (x : Cube m) :
        (fun i => Bool.xor (cubeCons b x i) (mask i)) =
          cubeCons (Bool.xor b (mask 0)) (fun i => Bool.xor (x i) (mask i.succ)) := by
      funext i
      refine Fin.cases rfl (fun k => rfl) i
    simp only [altSum,face]
    rw [hs (fun x => f (cubeCons (Bool.xor false (mask 0)) x)),
      hs (fun x => f (cubeCons (Bool.xor true (mask 0)) x))]
    cases sign <;> cases h : mask 0 <;> simp <;> abel

theorem altSum_flip_zero_iff {G : Type*} [AddCommGroup G] (m : ℕ)
    (mask : Cube m) (f : Cube m → G) :
    altSum m (fun x => f (fun i => Bool.xor (x i) (mask i))) = 0 ↔ altSum m f = 0 := by
  obtain ⟨sign,h⟩ := altSum_flip_signs (G := G) m mask
  rw [h f]
  cases sign <;> simp

private def orientedCube {m : ℕ} (C : OneHole.ClosedCrossingCube m) : ClosedCrossingCube m :=
  ⟨C.count,C.shadow,C.periodic,C.smooth,C.regular,C.visit,C.inPeriod,C.distinctVisits,
    C.paired,C.transverse,C.complete,C.mark,C.height,C.heightPeriodic,C.heightSmooth,
    C.switched,C.fixedOver,C.fixed⟩

private def underlyingShadow {m : ℕ} (C : ClosedCrossingCube m) : OneHole.PeriodicShadow C.count :=
  ⟨C.shadow,C.periodic,C.smooth,C.regular,C.visit,C.inPeriod,C.distinctVisits,C.paired,
    C.transverse,C.complete⟩

/-- Any allowed height choice in the project's cube gives the same oriented knot
as the canonical height choice on the underlying marked diagram. -/
theorem resolution_same_as_diagram {m : ℕ} (C : ClosedCrossingCube m) (b : Cube m) :
    SameOrientedType (resolved C b)
      (closedSource 1 0 ((underlyingShadow C).lift
        (OneHole.PeriodicShadow.faceBits C.mark b C.fixedOver))) := by
  let S := underlyingShadow C
  let bits := OneHole.PeriodicShadow.faceBits C.mark b C.fixedOver
  let height := OneHole.periodicVisitHeight S.visit (OneHole.PeriodicShadow.values bits)
  have position (j : Fin C.count) :
      if bits j then C.height b (C.visit (j,true)) < C.height b (C.visit (j,false))
      else C.height b (C.visit (j,false)) < C.height b (C.visit (j,true)) := by
    by_cases hj : j ∈ range C.mark
    · obtain ⟨i,rfl⟩ := hj
      simpa only [bits, OneHole.PeriodicShadow.marked] using C.switched b i
    · simpa only [bits, OneHole.PeriodicShadow.unmarked _ _ _ hj] using C.fixed b j hj
  have signed (j : Fin C.count) : 0 < S.heightGap height j / S.heightGap (C.height b) j := by
    have atCrossing := position j
    unfold OneHole.PeriodicShadow.heightGap
    simp only [height, OneHole.periodicVisitHeight_at _ _ S.inPeriod S.distinct,
      OneHole.PeriodicShadow.values]
    change 0 < _ / (C.height b (C.visit (j,false)) - C.height b (C.visit (j,true)))
    cases e : bits j <;> simp [e] at atCrossing ⊢
    · exact div_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr atCrossing)
    · exact atCrossing
  obtain ⟨H,hH⟩ := S.periodic_height_isotopy (C.height b) height (C.heightSmooth b).continuous
    (OneHole.periodicVisitHeight_smooth _ _).continuous (C.heightPeriodic b)
    (OneHole.periodicVisitHeight_periodic _ _) signed
  apply same_of_ambient
  exact ⟨H,fun x => hH (AddCircle.equivIco (1:ℝ) 0 x).val⟩

theorem order_iff_diagram_order {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (hv : Invariant v) : HasOrder (system d) v ↔ DiagramOrder d v := by
  constructor
  · intro h n S mark background
    exact h (orientedCube (S.cube mark background))
  · intro h C
    change altSum (d+1) (fun b => v (resolved C b)) = 0
    have eq : (fun b => v (resolved C b)) =
        fun b => v (closedSource 1 0 ((underlyingShadow C).lift
          (OneHole.PeriodicShadow.faceBits C.mark b C.fixedOver))) := by
      funext b
      exact hv _ _ (resolved_embedding C b) (resolution_same_as_diagram C b)
    rw [eq]
    exact h C.count (underlyingShadow C) C.mark C.fixedOver

#print axioms altSum_flip_zero_iff
#print axioms resolution_same_as_diagram
#print axioms order_iff_diagram_order
end
end KnotRemanence.Oriented.EndpointAudit
