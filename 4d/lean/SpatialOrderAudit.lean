import OrientedRemanence
import CrossingInput
namespace KnotRemanence.Oriented.SpatialOrderAudit
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- Smooth periodic distance proxy on the parameter circle. -/
def gap (s t : ℝ) := 1 - Real.cos ((t-s)*(2*Real.pi))
def bump (s δ t : ℝ) := Real.smoothTransition (2 - 2 * gap s t / δ)

theorem gap_pos {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (ne : t ≠ s) : 0 < gap s t := by
  apply sub_pos.mpr
  apply lt_of_le_of_ne (Real.cos_le_one _) 
  intro h
  have bounds : -1<t-s ∧ t-s<1 := by constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  have l : -(2*Real.pi)<(t-s)*(2*Real.pi) := by nlinarith [mul_pos (by linarith [bounds.1] : 0<t-s+1) Real.pi_pos]
  have r : (t-s)*(2*Real.pi)<2*Real.pi := by nlinarith [mul_pos (by linarith [bounds.2] : 0<1-(t-s)) Real.pi_pos]
  exact ne (sub_eq_zero.mp ((mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt l r).mp h)).resolve_right Real.two_pi_pos.ne'))

theorem bump_outside {s t δ : ℝ} (pos : 0<δ) (out : δ ≤ gap s t) : bump s δ t=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 2 ≤ 2*gap s t/δ := (le_div_iff₀ pos).mpr (by linarith)
  linarith
theorem bump_inside {s t δ : ℝ} (pos : 0<δ) (h : 2*gap s t ≤ δ) : bump s δ t=1 := by
  apply Real.smoothTransition.one_of_one_le
  have := (div_le_one pos).mpr h
  linarith

def displacement {m : ℕ} (q : Fin m × Bool → ℝ) (b : Cube m) (δ ε t : ℝ) : ℝ :=
  ∑ i, (if b i then ε else -ε) * bump (q (i,false)) δ t

/-- A restriction of the ordinary Vassiliev test to vertical resolutions.
K is an actual spatial immersion with exactly the designated double points.
The nonzero xy determinant makes vertical displacement transverse to both
tangents together. Each independently signed bump moves the first branch,
on a shrinking parameter arc, and leaves the other branch in place. -/
def SpatialOrder {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  ∀ (K : ℝ → Point3) (q : Fin (d+1) × Bool → ℝ),
    Function.Periodic K 1 → ContDiff ℝ ∞ K →
    (∀ t, deriv (pullProjection ∘ K) t ≠ 0) →
    (∀ a, q a ∈ Ico 0 1) → Function.Injective q →
    (∀ i, K (q (i,false)) = K (q (i,true))) →
    (∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≠ t → K s = K t →
      ∃ i e, s=q (i,e) ∧ t=q (i,!e)) →
    (∀ i, pullPlaneDet (deriv (pullProjection ∘ K) (q (i,false)))
      (deriv (pullProjection ∘ K) (q (i,true))) ≠ 0) →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ b, IsEmbedding (closedSource 1 0 (fun t =>
        pullPoint (K t 0) (K t 1) (K t 2 + displacement q b δ ε t)))) →
      altSum (d+1) (fun b => v (closedSource 1 0 (fun t =>
        pullPoint (K t 0) (K t 1) (K t 2 + displacement q b δ ε t)))) = 0

set_option maxHeartbeats 2000000 in
theorem order_of_spatial {G : Type*} [AddCommGroup G] {v : Curve → G} {d : ℕ}
    (inv : Invariant v) (order : SpatialOrder d v) : HasOrder (system d) v := by
  classical
  intro C
  let val (j : Fin C.count × Bool) : ℝ :=
    if j.1 ∈ range C.mark then 0 else OneHole.PeriodicShadow.values C.fixedOver j
  let h := OneHole.periodicVisitHeight C.visit val
  have atV (a) : h (C.visit a) = val a :=
    OneHole.periodicVisitHeight_at _ _ C.inPeriod C.distinctVisits _
  let f (t : ℝ) := pullPoint (C.shadow t).1 (C.shadow t).2 (h t)
  let m (a : Fin (d+1) × Bool) := (C.mark a.1,a.2)
  let q := C.visit ∘ m
  have inj : Function.Injective m := fun a b e => Prod.ext (C.mark.injective (congrArg Prod.fst e)) (congrArg (fun x : Fin C.count × Bool => x.2) e)
  have plane : pullProjection ∘ f = C.shadow := rfl
  have fper : Function.Periodic f 1 := fun t => by
    simp only [f,C.periodic t,show h (t+1)=h t from OneHole.periodicVisitHeight_periodic _ _ t]
  have fsm : ContDiff ℝ ∞ f := by
    have hh := OneHole.periodicVisitHeight_smooth C.visit val
    have hs := C.smooth
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hs.fst
    · exact hs.snd
    · exact hh
  have collide (i) : f (q (i,false)) = f (q (i,true)) := by
    dsimp only [f,q,Function.comp_apply,m]
    rw [C.paired,atV,atV]
    simp [val]
  have only : ∀ s∈Ico (0:ℝ) 1, ∀ t∈Ico (0:ℝ) 1, s≠t → f s=f t → ∃ i e, s=q (i,e) ∧ t=q (i,!e) := by
    intro s hs t ht diff eq
    obtain ⟨j,e,rfl,rfl⟩ := C.complete s hs t ht diff (congrArg pullProjection eq)
    by_cases mem : j ∈ range C.mark
    · obtain ⟨i,rfl⟩ := mem
      exact ⟨i,e,rfl,rfl⟩
    · have z := congrFun eq 2
      change h _=h _ at z
      rw [atV,atV] at z
      have absent : ¬ ∃ i, C.mark i = j := mem
      cases e <;> cases b : C.fixedOver j <;> norm_num [val,absent,OneHole.PeriodicShadow.values,b] at z
  have test := order f q fper fsm (by rw [plane]; exact C.regular) (fun a => C.inPeriod _) (C.distinctVisits.comp inj)
    collide only (fun i => by rw [plane]; exact C.transverse _)
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i : Fin (d+1), ∀ a : Fin C.count × Bool,
      a ≠ m (i,false) → δ < gap (q (i,false)) (C.visit a) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro a
    by_cases eq : a=m (i,false)
    · exact Eventually.of_forall (fun _ h => (h eq).elim)
    · exact (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (gap_pos (C.inPeriod _) (C.inPeriod _) (C.distinctVisits.ne eq)))).mono (fun _ h _ => h)
  have positive : ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x := self_mem_nhdsWithin
  obtain ⟨δ,hd,hd',testδ⟩ := (positive.and (small.and test)).exists
  obtain ⟨ε,he,zero⟩ := (positive.and testδ).exists
  change 0<δ at hd
  change 0<ε at he
  let ht (b : Cube (d+1)) (t : ℝ) := h t + displacement q b δ ε t
  have bumpval (i : Fin (d+1)) (a : Fin C.count × Bool) :
      bump (q (i,false)) δ (C.visit a) = if a=m (i,false) then 1 else 0 := by
    split_ifs with eq
    · subst a
      apply bump_inside hd
      simpa [q,gap] using hd.le
    · exact bump_outside hd (hd' i a eq).le
  have first (b) (i : Fin (d+1)) : ht b (q (i,false)) = if b i then ε else -ε := by
    change h (C.visit _) + ∑ k, _ = _
    rw [atV]
    simp only [m,val,Set.mem_range_self,ite_true,zero_add]
    apply Eq.trans (Finset.sum_eq_single i ?_ ?_)
    · rw [bump_inside hd (by simp [gap]; exact hd.le),mul_one]
    · intro j _ ne
      rw [show q (i,false)=C.visit (m (i,false)) from rfl,bumpval,ite_eq_right (fun eq => ne (congrArg Prod.fst (inj eq)).symm)]
      simp
    · simp
  have other (b) (a : Fin C.count × Bool) (no : ∀ i, a ≠ m (i,false)) : ht b (C.visit a) = val a := by
    unfold ht displacement
    rw [atV,Finset.sum_eq_zero (fun i _ => by rw [bumpval,ite_eq_right (no i),mul_zero]),add_zero]
  let D : ClosedCrossingCube (d+1) := { C with
    height := ht
    heightPeriodic := fun b t => by
      unfold ht displacement bump gap
      rw [show h (t+1)=h t from OneHole.periodicVisitHeight_periodic _ _ t]
      apply congrArg (h t + ·)
      apply Finset.sum_congr rfl
      intro i _
      rw [show (t+1-q (i,false))*(2*Real.pi)=(t-q (i,false))*(2*Real.pi)+2*Real.pi by ring,Real.cos_add_two_pi]
    heightSmooth := fun b => by
      apply (OneHole.periodicVisitHeight_smooth _ _).add
      unfold displacement bump gap
      fun_prop
    switched := fun b i => by
      rw [show C.visit (C.mark i,false) = q (i,false) from rfl,first,other b _ (fun _ eq => Bool.noConfusion (congrArg Prod.snd eq))]
      cases b i <;> simp [val,he]
    fixed := fun b j unmarked => by
      have no (e : Bool) (i : Fin (d+1)) : (j,e) ≠ m (i,false) := fun eq => unmarked ⟨i,(congrArg Prod.fst eq).symm⟩
      rw [other b _ (no _),other b _ (no _)]
      have absent : ¬ ∃ i, C.mark i=j := unmarked
      cases eq : C.fixedOver j <;> norm_num [val,absent,OneHole.PeriodicShadow.values,eq] }
  have zero := zero (fun b => resolved_embedding D b)
  change altSum (d+1) (fun b => v (resolved D b))=0 at zero
  change altSum (d+1) (fun b => v (resolved C b))=0
  rw [← zero]
  apply congrArg (altSum (d+1))
  funext b
  exact (inv _ _ (resolved_embedding C b) (EndpointAudit.resolution_same_as_diagram C b)).trans
    (inv _ _ (resolved_embedding D b) (EndpointAudit.resolution_same_as_diagram D b)).symm

#print axioms order_of_spatial
end
end KnotRemanence.Oriented.SpatialOrderAudit
