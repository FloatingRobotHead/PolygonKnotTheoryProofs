import TrexagonCompat
import GraphConcreteBasic

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
open OneHole OneHole.Extraction
set_option maxHeartbeats 1600000

theorem source_arc_injective (K : AnalyticKnot) {a b : ℝ}
    (ordered : a<b) (short : b<a+1) :
    InjOn (sourceArcAt K (a,b)) (Icc (0:ℝ) 1) := by
  obtain ⟨C,_,bound⟩ := source_arc_inverse_bound K ordered short
  intro s hs t ht eq
  have h := bound s hs t ht
  rw [eq,dist_self,mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

theorem source_arc_parameter_mem {a b u : ℝ} (ab : a≤b) (hu : u∈Icc (0:ℝ) 1) :
    (1-u)*a+u*b∈Icc a b := by
  constructor
  · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr ab)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ab)]

theorem source_closure_arcs_separated (K : AnalyticKnot) {a b : ℝ}
    (ordered : a<b) (short : b<a+1) (simple : simpleClosure K a b)
    (initial : LinearIndependent ℝ ![K.curve b-K.curve a,deriv K.curve a])
    (terminal : LinearIndependent ℝ ![K.curve a-K.curve b,deriv K.curve b]) :
    ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      min (s+t) ((1-s)+(1-t))≤
        C*dist (sourceArcAt K (a,b) s) (edge (K.curve a) (K.curve b) t) := by
  have sourceC : Continuous (sourceArcAt K (a,b)) := by
    have kc := (K.analytic.contDiff (n:=1)).continuous
    unfold sourceArcAt
    fun_prop
  have chordC : Continuous (edge (K.curve a) (K.curve b)) := by unfold edge;fun_prop
  have hs0 : HasDerivAt (sourceArcAt K (a,b)) ((b-a) • deriv K.curve a) 0 := by
    simpa only [sub_zero,one_mul,zero_mul,add_zero] using! sourceArcAt_hasDerivAt K (a,b) 0
  have hs1 : HasDerivAt (sourceArcAt K (a,b)) ((b-a) • deriv K.curve b) 1 := by
    simpa only [sub_self,zero_mul,one_mul,zero_add] using! sourceArcAt_hasDerivAt K (a,b) 1
  have ind0 := pair_scale_first (LinearIndependent.pair_symm_iff.mp initial)
    (sub_ne_zero.mpr ordered.ne')
  have reverse : K.curve a-K.curve b=-(K.curve b-K.curve a) := by abel
  rw [reverse,LinearIndependent.pair_neg_left_iff] at terminal
  have ind1 := pair_scale_first (LinearIndependent.pair_symm_iff.mp terminal)
    (sub_ne_zero.mpr ordered.ne')
  apply parallel_arcs_separated sourceC chordC
    (by simp [sourceArcAt,edge]) (by simp [sourceArcAt,edge])
    hs0 (edge_hasDerivAt _ _ 0) hs1 (edge_hasDerivAt _ _ 1) ind0 ind1
  intro s hs t ht eq
  by_cases t0 : t=0
  · left
    refine ⟨?_,t0⟩
    apply source_arc_injective K ordered short hs (by simp)
    simpa [t0,sourceArcAt,edge] using! eq
  by_cases t1 : t=1
  · right
    refine ⟨?_,t1⟩
    apply source_arc_injective K ordered short hs (by simp)
    simpa [t1,sourceArcAt,edge] using! eq
  have tl : 0<t := lt_of_le_of_ne ht.1 (Ne.symm t0)
  have tr : t<1 := lt_of_le_of_ne ht.2 t1
  have inner : 1-t∈Ioo (0:ℝ) 1 := by constructor <;> linarith
  have flip : edge (K.curve b) (K.curve a) (1-t)=edge (K.curve a) (K.curve b) t := by
    unfold edge
    module
  exact False.elim (Set.disjoint_left.mp simple
    ⟨1-t,inner,flip⟩
    ⟨(1-s)*a+s*b,source_arc_parameter_mem ordered.le hs,eq⟩)

theorem sourceArcAt_reverse (K : AnalyticKnot) (a b u : ℝ) :
    sourceArcAt K (b,a) u=sourceArcAt K (a,b) (1-u) := by
  unfold sourceArcAt
  congr 1
  ring

theorem reversed_source_closure_arcs_separated (K : AnalyticKnot) {a b : ℝ}
    (ordered : a<b) (short : b<a+1) (simple : simpleClosure K a b)
    (initial : LinearIndependent ℝ ![K.curve b-K.curve a,deriv K.curve a])
    (terminal : LinearIndependent ℝ ![K.curve a-K.curve b,deriv K.curve b]) :
    ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      min (s+t) ((1-s)+(1-t))≤
        C*dist (sourceArcAt K (b,a) s) (edge (K.curve b) (K.curve a) t) := by
  obtain ⟨C,Cp,bound⟩ := source_closure_arcs_separated K ordered short simple initial terminal
  refine ⟨C,Cp,?_⟩
  intro s hs t ht
  have hs' : 1-s∈Icc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have flip : edge (K.curve b) (K.curve a) t=edge (K.curve a) (K.curve b) (1-t) := by
    unfold edge
    module
  rw [sourceArcAt_reverse,flip]
  simpa only [sub_sub_cancel,min_comm] using! bound (1-s) hs' (1-t) ht'

theorem incident_arcs_of_inverse_bound {f g : ℝ → Space} {U V : Space} {C : ℝ}
    (cf : Continuous f) (cg : Continuous g) (same : f 0=g 0)
    (hf : HasDerivAt f U 0) (hg : HasDerivAt g V 0)
    (ind : LinearIndependent ℝ ![U,V])
    (self : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,|s-t|≤C*dist (f s) (f t))
    (only : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f s=g t → t=0) :
    ∃D>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,s+t≤D*dist (f s) (g t) := by
  apply incident_arcs_separated cf cg same hf hg ind
  intro s hs t ht eq
  have t0 := only s hs t ht eq
  have value : f s=f 0 := by rw [eq,t0,same]
  have s0 := self s hs 0 (by simp)
  rw [value,dist_self,mul_zero,sub_zero] at s0
  exact ⟨abs_eq_zero.mp (le_antisymm s0 (abs_nonneg s)),t0⟩

end
end Trefoil.GraphMotion
