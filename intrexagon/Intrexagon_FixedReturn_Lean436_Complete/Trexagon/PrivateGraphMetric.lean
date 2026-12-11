import TrexagonCompat
import SourceLoopMetric

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
open OneHole OneHole.Extraction
set_option maxHeartbeats 400000

structure FiveArcSeparation (f : Fin 5 → ℝ → Space) (C : ℝ) : Prop where
  selfSep : ∀i s,s∈Icc (0:ℝ) 1 → ∀t,t∈Icc (0:ℝ) 1 →
    |s-t| ≤ C*dist (f i s) (f i t)
  leftSep : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
    min (s+t) ((1-s)+(1-t)) ≤ C*dist (f 0 s) (f 1 t)
  rightSep : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
    min (s+t) ((1-s)+(1-t)) ≤ C*dist (f 2 s) (f 3 t)
  crossSep : ∀i j : Fin 5,i<2 → 2 ≤ j → j<4 →
    ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,1 ≤ C*dist (f i s) (f j t)
  earlySep : ∀i : Fin 5,i<2 → ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
    s+t ≤ C*dist (f i s) (f 4 t)
  lateSep : ∀i : Fin 5,2 ≤ i → i<4 → ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
    s+(1-t) ≤ C*dist (f i s) (f 4 t)

theorem private_graph_separation (K : AnalyticKnot) {a l r b : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (simpleL : simpleClosure K a l) (simpleR : simpleClosure K r b)
    (apart : Disjoint (closedArc K a l) (closedArc K r b))
    (angleA : LinearIndependent ℝ ![K.curve l-K.curve a,deriv K.curve a])
    (angleL : LinearIndependent ℝ ![K.curve a-K.curve l,deriv K.curve l])
    (angleR : LinearIndependent ℝ ![K.curve b-K.curve r,deriv K.curve r])
    (angleB : LinearIndependent ℝ ![K.curve r-K.curve b,deriv K.curve b])
    (returnA : LinearIndependent ℝ ![K.curve b-K.curve a,deriv K.curve a])
    (returnB : LinearIndependent ℝ ![K.curve a-K.curve b,deriv K.curve b])
    (offL : ∀q : ℝ,K.curve l≠edge (K.curve a) (K.curve b) q)
    (offR : ∀q : ℝ,K.curve r≠edge (K.curve a) (K.curve b) q)
    (returnOnly : ∀q∈Icc (0:ℝ) 1,
      (edge (K.curve a) (K.curve b) q∈closedArc K a l → q=0) ∧
      (edge (K.curve a) (K.curve b) q∈closedArc K r b → q=1)) :
    ∃C : ℝ≥0,1 ≤ C ∧ FiveArcSeparation (privateGraphArc K ((a,l),(r,b))) C := by
  classical
  let f := privateGraphArc K ((a,l),(r,b))
  have lab : l<a+1 := (lr.trans rb).trans short
  have brb : b<r+1 := by linarith
  have ab : a<b := al.trans (lr.trans rb)
  have neAL : K.curve a≠K.curve l := (curve_distinct_short K al lab).symm
  have neBR : K.curve b≠K.curve r := curve_distinct_short K rb brb
  have neAB : K.curve a≠K.curve b := (curve_distinct_short K ab short).symm
  have selfEach (i : Fin 5) : ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      |s-t| ≤ C*dist (f i s) (f i t) := by
    fin_cases i
    · simpa only [Real.dist_eq] using! source_arc_inverse_bound K al lab
    · obtain ⟨C,Cp,h⟩ := edge_inverse_bound neAL
      exact ⟨C,Cp,fun s _ t _ => h s t⟩
    · exact source_arc_reverse_inverse_bound K rb brb
    · obtain ⟨C,Cp,h⟩ := edge_inverse_bound neBR
      exact ⟨C,Cp,fun s _ t _ => h s t⟩
    · obtain ⟨C,Cp,h⟩ := edge_inverse_bound neAB
      exact ⟨C,Cp,fun s _ t _ => h s t⟩
  have leftEach := source_closure_arcs_separated K al lab simpleL angleA angleL
  have rightEach := reversed_source_closure_arcs_separated K rb brb simpleR angleR angleB
  have inLeft (i : Fin 5) (hi : i<2) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      f i s∈closedArc K a l := by
    have images := (privateGraphArc_loop_images K (z:=((a,l),(r,b))) al.le rb.le).1
    rw [←images]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact Or.inl ⟨s,hs,rfl⟩
    · exact Or.inr ⟨s,hs,rfl⟩
  have inRight (i : Fin 5) (lo : 2 ≤ i) (hi : i<4) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      f i s∈closedArc K r b := by
    have images := (privateGraphArc_loop_images K (z:=((a,l),(r,b))) al.le rb.le).2
    rw [←images]
    rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
    · exact Or.inl ⟨s,hs,rfl⟩
    · exact Or.inr ⟨s,hs,rfl⟩
  have crossEach (ij : Fin 5×Fin 5) : ∃C>0,ij.1<2 → 2 ≤ ij.2 → ij.2<4 →
      ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,1 ≤ C*dist (f ij.1 s) (f ij.2 t) := by
    by_cases conditions : ij.1<2 ∧ 2 ≤ ij.2 ∧ ij.2<4
    · obtain ⟨C,Cp,bound⟩ := disjoint_arc_distance_bound
        (privateGraphArc_continuous K _ ij.1) (privateGraphArc_continuous K _ ij.2)
        (apart.mono (by rintro _ ⟨s,hs,rfl⟩;exact inLeft _ conditions.1 s hs)
          (by rintro _ ⟨t,ht,rfl⟩;exact inRight _ conditions.2.1 conditions.2.2 t ht))
      exact ⟨C,Cp,fun _ _ _ => bound⟩
    · exact ⟨1,zero_lt_one,fun h₁ h₂ h₃ => False.elim (conditions ⟨h₁,h₂,h₃⟩)⟩
  have earlyEach (i : Fin 5) : ∃C>0,i<2 →
      ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+t ≤ C*dist (f i s) (f 4 t) := by
    by_cases hi : i<2
    · obtain ⟨C,_,self⟩ := selfEach i
      have only : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f i s=f 4 t → t=0 := by
        intro s hs t ht eq
        apply (returnOnly t ht).1
        change f 4 t∈closedArc K a l
        rw [←eq]
        exact inLeft i hi s hs
      have same : f i 0=f 4 0 := by
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        all_goals simp [f,privateGraphArc,sourceArcAt,edge]
      have cont := privateGraphArc_continuous K ((a,l),(r,b)) i
      have retcont := privateGraphArc_continuous K ((a,l),(r,b)) 4
      have der : HasDerivAt (f 4) (K.curve b-K.curve a) 0 := edge_hasDerivAt _ _ _
      have witness : ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+t ≤ C*dist (f i s) (f 4 t) := by
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · apply incident_arcs_of_inverse_bound cont retcont same
            (U:=(l-a) • deriv K.curve a) (V:=K.curve b-K.curve a)
            (by simpa [f,privateGraphArc,sourceArcAt] using! sourceArcAt_hasDerivAt K (a,l) 0)
            der (pair_scale_first (LinearIndependent.pair_symm_iff.mp returnA)
              (sub_ne_zero.mpr al.ne')) self only
        · exact incident_arcs_of_inverse_bound cont retcont same
            (edge_hasDerivAt _ _ _) der (chord_return_independent neAB offL) self only
      obtain ⟨D,Dp,bound⟩ := witness
      exact ⟨D,Dp,fun _ => bound⟩
    · exact ⟨1,zero_lt_one,fun h => False.elim (hi h)⟩
  have lateEach (i : Fin 5) : ∃C>0,2 ≤ i → i<4 →
      ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+(1-t) ≤ C*dist (f i s) (f 4 t) := by
    by_cases hi : 2 ≤ i ∧ i<4
    · obtain ⟨C,_,self⟩ := selfEach i
      let g := edge (K.curve b) (K.curve a)
      have flip (t : ℝ) : g t=f 4 (1-t) := by
        change edge (K.curve b) (K.curve a) t = edge (K.curve a) (K.curve b) (1-t)
        simp only [edge, sub_sub_cancel]
        exact add_comm _ _
      have gcont : Continuous g := by
        change Continuous (fun u : ℝ => (1-u) • K.curve b+u • K.curve a)
        fun_prop
      have only : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f i s=g t → t=0 := by
        intro s hs t ht eq
        have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have member : f 4 (1-t)∈closedArc K r b := by
          rw [←flip,←eq]
          exact inRight i hi.1 hi.2 s hs
        have one := (returnOnly (1-t) ht').2 member
        linarith
      have same : f i 0=g 0 := by
        rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
        all_goals simp [f,g,privateGraphArc,sourceArcAt,edge]
      have cont := privateGraphArc_continuous K ((a,l),(r,b)) i
      have off : ∀q : ℝ,K.curve r≠edge (K.curve b) (K.curve a) q := by
        intro q eq
        apply offR (1-q)
        exact eq.trans (flip q)
      have witness : ∃D>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+t ≤ D*dist (f i s) (g t) := by
        rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
        · apply incident_arcs_of_inverse_bound cont gcont same
            (U:=(r-b) • deriv K.curve b) (V:=K.curve a-K.curve b)
            (by simpa [f,privateGraphArc,sourceArcAt] using! sourceArcAt_hasDerivAt K (b,r) 0)
            (edge_hasDerivAt _ _ _) (pair_scale_first (LinearIndependent.pair_symm_iff.mp returnB)
              (sub_ne_zero.mpr rb.ne)) self only
        · exact incident_arcs_of_inverse_bound cont gcont same
            (edge_hasDerivAt _ _ _) (edge_hasDerivAt _ _ _)
            (chord_return_independent neAB.symm off) self only
      obtain ⟨D,Dp,bound⟩ := witness
      refine ⟨D,Dp,fun _ _ s hs t ht => ?_⟩
      have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      simpa only [flip,sub_sub_cancel] using! bound s hs (1-t) ht'
    · exact ⟨1,zero_lt_one,fun lo up => False.elim (hi ⟨lo,up⟩)⟩
  obtain ⟨Cs,Cs1,self⟩ := uniform_finite_bound
    (fun i C => ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,|s-t| ≤ C*dist (f i s) (f i t))
    (by intro i c d cd h s hs t ht;exact (h s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)) selfEach
  obtain ⟨Cc,Cc1,cross⟩ := uniform_finite_bound
    (fun ij : Fin 5×Fin 5 => fun C => ij.1<2 → 2 ≤ ij.2 → ij.2<4 →
      ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,1 ≤ C*dist (f ij.1 s) (f ij.2 t))
    (by
      intro i c d cd h hi hj jk s hs t ht
      exact (h hi hj jk s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)) crossEach
  obtain ⟨Ce,Ce1,early⟩ := uniform_finite_bound
    (fun i C => i<2 → ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+t ≤ C*dist (f i s) (f 4 t))
    (by
      intro i c d cd h hi s hs t ht
      exact (h hi s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)) earlyEach
  obtain ⟨Ct,Ct1,late⟩ := uniform_finite_bound
    (fun i C => 2 ≤ i → i<4 → ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+(1-t) ≤ C*dist (f i s) (f 4 t))
    (by
      intro i c d cd h lo hi s hs t ht
      exact (h lo hi s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)) lateEach
  obtain ⟨Cl,Clp,left⟩ := leftEach
  obtain ⟨Cr,Crp,right⟩ := rightEach
  let C : ℝ := Cs+Cl+Cr+Cc+Ce+Ct
  have cs : Cs ≤ C := by dsimp [C];linarith
  have cl : Cl ≤ C := by dsimp [C];linarith
  have cr : Cr ≤ C := by dsimp [C];linarith
  have cc : Cc ≤ C := by dsimp [C];linarith
  have ce : Ce ≤ C := by dsimp [C];linarith
  have ct : Ct ≤ C := by dsimp [C];linarith
  have C1 : 1 ≤ C := Cs1.trans cs
  refine ⟨⟨C,by linarith⟩,by exact_mod_cast C1,?_⟩
  constructor
  · intro i s hs t ht
    exact (self i s hs t ht).trans (mul_le_mul_of_nonneg_right cs dist_nonneg)
  · intro s hs t ht
    exact (left s hs t ht).trans (mul_le_mul_of_nonneg_right cl dist_nonneg)
  · intro s hs t ht
    exact (right s hs t ht).trans (mul_le_mul_of_nonneg_right cr dist_nonneg)
  · intro i j hi lo hj s hs t ht
    exact (cross (i,j) hi lo hj s hs t ht).trans (mul_le_mul_of_nonneg_right cc dist_nonneg)
  · intro i hi s hs t ht
    exact (early i hi s hs t ht).trans (mul_le_mul_of_nonneg_right ce dist_nonneg)
  · intro i lo hi s hs t ht
    exact (late i lo hi s hs t ht).trans (mul_le_mul_of_nonneg_right ct dist_nonneg)

end
end Trefoil.GraphMotion
