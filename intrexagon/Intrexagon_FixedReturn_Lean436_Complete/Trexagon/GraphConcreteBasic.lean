import TrexagonCompat
import PrivateGraphParameters
import PrivateReturnIncidence
import PrivateGraphTangents

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem edge_hasDerivAt (A B : Space) (u : ℝ) :
    HasDerivAt (edge A B) (B-A) u := by
  have h := (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).smul_const A).add
    ((hasDerivAt_id u).smul_const B)
  convert! h using 1 <;> simp [edge] <;> module

theorem edge_inverse_bound {A B : Space} (ab : A≠B) :
    ∃C>0,∀s t : ℝ,|s-t|≤C*dist (edge A B s) (edge A B t) := by
  have nz : B-A≠0 := sub_ne_zero.mpr ab.symm
  have pos : 0<‖B-A‖ := norm_pos_iff.mpr nz
  refine ⟨‖B-A‖⁻¹,inv_pos.mpr pos,?_⟩
  intro s t
  have eq : edge A B s-edge A B t=(s-t) • (B-A) := by unfold edge;module
  rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs]
  exact le_of_eq (by field_simp)

theorem pair_scale_first {U V : Space} (ind : LinearIndependent ℝ ![U,V])
    {q : ℝ} (nz : q≠0) : LinearIndependent ℝ ![q • U,V] := by
  have h := (LinearIndependent.pair_add_smul_add_smul_iff
    (x:=U) (y:=V) q (0:ℝ) (0:ℝ) (1:ℝ)).mpr ⟨ind,by simpa using! nz⟩
  simpa using! h

theorem source_arc_reverse_inverse_bound (K : AnalyticKnot) {a b : ℝ}
    (ordered : a<b) (short : b<a+1) :
    ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      |s-t|≤C*dist (OneHole.Extraction.sourceArcAt K (b,a) s)
        (OneHole.Extraction.sourceArcAt K (b,a) t) := by
  obtain ⟨C,Cp,bound⟩ := source_arc_inverse_bound K ordered short
  have flip (u : ℝ) : OneHole.Extraction.sourceArcAt K (b,a) u=
      OneHole.Extraction.sourceArcAt K (a,b) (1-u) := by
    unfold OneHole.Extraction.sourceArcAt
    congr 1
    ring
  refine ⟨C,Cp,?_⟩
  intro s hs t ht
  have hs' : 1-s∈Icc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [flip,flip]
  have h := bound (1-s) hs' (1-t) ht'
  simpa only [Real.dist_eq,show 1-s-(1-t)=-(s-t) by ring,abs_neg] using! h

theorem chord_return_independent {A B P : Space} (ab : A≠B)
    (off : ∀q : ℝ,P≠edge A B q) : LinearIndependent ℝ ![P-A,B-A] := by
  apply linearIndependent_fin2.mpr
  refine ⟨sub_ne_zero.mpr ab.symm,?_⟩
  intro q eq
  change q • (B-A)=P-A at eq
  apply off q
  have equal : P=A+q • (B-A) := by rw [eq];abel
  rw [equal]
  unfold edge
  module

theorem uniform_finite_bound {ι : Type*} [Fintype ι]
    (P : ι → ℝ → Prop)
    (grow : ∀i c d,c≤d → P i c → P i d)
    (each : ∀i,∃c>0,P i c) : ∃C : ℝ,1≤C ∧ ∀i,P i C := by
  classical
  choose c cp good using each
  let C : ℝ := 1+∑i,c i
  have sumNonneg : 0≤∑i,c i := Finset.sum_nonneg (fun i _ => (cp i).le)
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro i
  have leSum : c i≤∑i,c i := Finset.single_le_sum (fun j _ => (cp j).le) (Finset.mem_univ i)
  exact grow i (c i) C (by dsimp [C];linarith) (good i)

end
end Trefoil.GraphMotion
