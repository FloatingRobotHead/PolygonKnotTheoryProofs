import TrexagonCompat
import GraphArcSeparation
import GraphDisplacementExtension

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 1600000

theorem five_arc_displacement_bound
    (f d : Fin 5 → ℝ → Space) {C k : ℝ≥0}
    (selfSep : ∀i s, s∈Icc (0:ℝ) 1 → ∀t, t∈Icc (0:ℝ) 1 →
      |s-t|≤C*dist (f i s) (f i t))
    (leftSep : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      min (s+t) ((1-s)+(1-t))≤C*dist (f 0 s) (f 1 t))
    (rightSep : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      min (s+t) ((1-s)+(1-t))≤C*dist (f 2 s) (f 3 t))
    (crossSep : ∀i j : Fin 5,i<2 → 2≤j → j<4 →
      ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,1≤C*dist (f i s) (f j t))
    (earlySep : ∀i : Fin 5,i<2 → ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      s+t≤C*dist (f i s) (f 4 t))
    (lateSep : ∀ (i : Fin 5), (2 : Fin 5) ≤ i → i < 4 → ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      s+(1-t)≤C*dist (f i s) (f 4 t))
    (dl : ∀i,LipschitzOnWith k (d i) (Icc (0:ℝ) 1))
    (db : ∀i s,s∈Icc (0:ℝ) 1 → ‖d i s‖≤k)
    (vertices : d 0 0=d 1 0 ∧ d 0 1=d 1 1 ∧
      d 2 0=d 3 0 ∧ d 2 1=d 3 1 ∧
      d 0 0=d 4 0 ∧ d 1 0=d 4 0 ∧ d 2 0=d 4 1 ∧ d 3 0=d 4 1) :
    ∀i j s,s∈Icc (0:ℝ) 1 → ∀t,t∈Icc (0:ℝ) 1 →
      dist (d i s) (d j t)≤(2*k*C)*dist (f i s) (f j t) := by
  obtain ⟨v01,v11,v23,v33,v04,v14,v24,v34⟩ := vertices
  have grow {i j : Fin 5} {s t : ℝ}
      (h : dist (d i s) (d j t)≤(k*C)*dist (f i s) (f j t)) :
      dist (d i s) (d j t)≤(2*k*C)*dist (f i s) (f j t) := by
    have nn : 0≤(k:ℝ)*(C:ℝ)*dist (f i s) (f j t) := by positivity
    nlinarith
  have self (i : Fin 5) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
      (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      dist (d i s) (d i t)≤(2*k*C)*dist (f i s) (f i t) := by
    apply grow
    have first := (dl i).dist_le_mul s hs t ht
    have second := mul_le_mul_of_nonneg_left (selfSep i s hs t ht) k.property
    exact first.trans (by simpa only [Real.dist_eq,mul_assoc] using! second)
  have upper (i j : Fin 5) (ij : i<j) :
      ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
        dist (d i s) (d j t)≤(2*k*C)*dist (f i s) (f j t) := by
    fin_cases i <;> fin_cases j <;> norm_num at ij
    · intro s hs t ht
      exact grow (compatible_parallel_displacements leftSep (dl 0) (dl 1) v01 v11 s hs t ht)
    · exact disjoint_displacements_bound (crossSep 0 2 (by decide) (by decide) (by decide)) (db 0) (db 2)
    · exact disjoint_displacements_bound (crossSep 0 3 (by decide) (by decide) (by decide)) (db 0) (db 3)
    · intro s hs t ht
      exact grow (compatible_incident_displacements (earlySep 0 (by decide)) (dl 0) (dl 4) v04 s hs t ht)
    · exact disjoint_displacements_bound (crossSep 1 2 (by decide) (by decide) (by decide)) (db 1) (db 2)
    · exact disjoint_displacements_bound (crossSep 1 3 (by decide) (by decide) (by decide)) (db 1) (db 3)
    · intro s hs t ht
      exact grow (compatible_incident_displacements (earlySep 1 (by decide)) (dl 1) (dl 4) v14 s hs t ht)
    · intro s hs t ht
      exact grow (compatible_parallel_displacements rightSep (dl 2) (dl 3) v23 v33 s hs t ht)
    · intro s hs t ht
      exact grow (compatible_opposite_incident_displacements
        (lateSep 2 (by decide) (by decide)) (dl 2) (dl 4) v24 s hs t ht)
    · intro s hs t ht
      exact grow (compatible_opposite_incident_displacements
        (lateSep 3 (by decide) (by decide)) (dl 3) (dl 4) v34 s hs t ht)
  intro i j s hs t ht
  rcases lt_trichotomy i j with less|same|greater
  · exact upper i j less s hs t ht
  · subst j
    exact self i s hs t ht
  · simpa only [dist_comm] using! upper j i greater t ht s hs

theorem five_arc_motion_with_core
    (f d : Fin 5 → ℝ → Space) (Q : Set Space) (a : Space → Space)
    {C k : ℝ≥0} (C1 : 1≤C)
    (pair : ∀i j s,s∈Icc (0:ℝ) 1 → ∀t,t∈Icc (0:ℝ) 1 →
      dist (d i s) (d j t)≤(2*k*C)*dist (f i s) (f j t))
    (db : ∀i s,s∈Icc (0:ℝ) 1 → ‖d i s‖≤k)
    (al : LipschitzWith k a) (ab : ∀x∈Q,‖a x‖≤k)
    (fitReturn : ∀t∈Icc (0:ℝ) 1,d 4 t=a (f 4 t))
    (far : ∀i : Fin 5,i≠4 → ∀t∈Icc (0:ℝ) 1,∀x∈Q,
      1≤C*dist (f i t) x)
    (small : coordinateExtensionFactor*(2*k*C)<1) :
    ∃H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time×Space => H z.1 z.2) ∧
      Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧
      (∀x,H 0 x=x) ∧
      (∀t i u,u∈Icc (0:ℝ) 1 → H t (f i u)=f i u+(t:ℝ) • d i u) ∧
      ∀t x,x∈Q → H t x=x+(t:ℝ) • a x := by
  let P := (Fin 5×Time) ⊕ Q
  let F : P → Space := Sum.elim (fun z => f z.1 z.2) (fun x => x.val)
  let D : P → Space := Sum.elim (fun z => d z.1 z.2) (fun x => a x.val)
  have ksmall : (k:ℝ)≤2*(k:ℝ)*(C:ℝ) := by
    have c1 : (1:ℝ)≤C := C1
    have one : (k:ℝ)≤(k:ℝ)*(C:ℝ) := by simpa using! mul_le_mul_of_nonneg_left c1 k.property
    have nonnegative : 0≤(k:ℝ)*(C:ℝ) := mul_nonneg k.property C.property
    calc
      (k:ℝ)≤(k:ℝ)*(C:ℝ) := one
      _ ≤ 2*((k:ℝ)*(C:ℝ)) := by linarith
      _ = _ := by ring
  have mixed (i : Fin 5) (t : Time) (x : Q) :
      dist (d i t) (a x)≤(2*k*C)*dist (f i t) x := by
    by_cases ir : i=4
    · subst i
      rw [fitReturn t t.property]
      exact (al.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right ksmall dist_nonneg)
    · have short : dist (d i t) (a x)≤2*(k:ℝ) :=
        (dist_le_norm_add_norm (d i t) (a x)).trans (by linarith [db i t t.property,ab x x.property])
      have estimate := mul_le_mul_of_nonneg_left (far i ir t t.property x x.property)
        (mul_nonneg (show (0:ℝ)≤2 by norm_num) k.property)
      exact short.trans (by simpa only [mul_one,mul_assoc] using! estimate)
  have bound : ∀x y : P,dist (D x) (D y)≤(2*k*C)*dist (F x) (F y) := by
    intro x y
    rcases x with ⟨i,t⟩|x <;> rcases y with ⟨j,u⟩|y
    · exact pair i j t t.property u u.property
    · exact mixed i t y
    · simpa only [D,F,Sum.elim_inr,Sum.elim_inl,dist_comm] using! mixed j u x
    · exact (al.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right ksmall dist_nonneg)
  obtain ⟨H,cf,ci,start,fit⟩ := small_parametrized_graph_motion F D (c:=2*k*C) (by
    intro x y
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using! bound x y) small
  refine ⟨H,cf,ci,start,?_,?_⟩
  · intro t i u hu
    exact fit t (Sum.inl (i,⟨u,hu⟩))
  · intro t x hx
    exact fit t (Sum.inr ⟨x,hx⟩)

end
end Trefoil.GraphMotion
