import TrexagonCompat
import Trefoil.ContactClassification
import Mathlib.LinearAlgebra.Determinant

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

private theorem dependent_velocity {A D B : Space} (anchor : LinearIndependent ℝ ![D,A])
    (det : binormalForm A D B=0) : ∃ k μ : ℝ, B=k • A+μ • D := by
  classical
  let v : Fin 3 → Space := ![B,D,A]
  have dep : ¬LinearIndependent ℝ v := by
    intro ind
    let basis := basisOfLinearIndependentOfCardEqFinrank ind
      (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
    let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have nz := (e.isUnit_det basis).ne_zero
    have bv : (basis : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    apply nz
    rw [bv,Module.Basis.det_apply,Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply,e,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
    change B 0 * D 1 * A 2 - B 0 * A 1 * D 2 - D 0 * B 1 * A 2 +
      D 0 * A 1 * B 2 + A 0 * B 1 * D 2 - A 0 * D 1 * B 2 = 0
    change (A 1*D 2-A 2*D 1)*B 0 + (A 2*D 0-A 0*D 2)*B 1 + (A 0*D 1-A 1*D 0)*B 2 = 0 at det
    linear_combination -det
  have mem : B∈Submodule.span ℝ (range ![D,A]) := Classical.byContradiction (fun out => dep (anchor.finCons out))
  rw [Matrix.range_cons_cons_empty,Submodule.mem_span_pair] at mem
  obtain ⟨μ,k,eq⟩ := mem
  exact ⟨k,μ,eq.symm.trans (add_comm ..)⟩

theorem FullLineTracking.developable_velocity {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t)
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a]) (det : rulingDet K R.endpoint a=0) :
    ∃ k μ : ℝ, ∀ x : ℝ, lineVelocity K R.endpoint a x =
      (1-x+x*k) • deriv K.curve a+(x*μ) • (K.curve t-K.curve a) := by
  change binormalForm (deriv K.curve a) (K.curve (R.endpoint a)-K.curve a)
    (deriv R.endpoint a • deriv K.curve (R.endpoint a))=0 at det
  rw [R.atAnchor] at det
  obtain ⟨k,μ,eq⟩ := dependent_velocity anchor det
  refine ⟨k,μ,fun x => ?_⟩
  rw [lineVelocity,R.atAnchor,eq]
  module

theorem TrackedHit.focal_of_parallel {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t}
    (P : TrackedHit R u z) (par : ∃ c : ℝ, deriv K.curve u=c • (K.curve t-K.curve a)) :
    FocalCoordinate K R.endpoint a z := by
  obtain ⟨k,along⟩ := par
  have eq := P.velocity
  rw [along,smul_smul] at eq
  refine ⟨deriv P.g a*k-deriv P.h a,?_⟩
  rw [R.atAnchor,sub_smul,eq]
  abel

structure ContactRuling (K : AnalyticKnot) (a t : ℝ) where
  tracking : FullLineTracking K a t
  distinct : K.curve t≠K.curve a
  anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a]
  finiteHits : (supportingLineHits K a t a (a+1)).Finite
  fans : ∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)
  torsion : ∀ u ∈ Icc a (a+1), endpointTangent K a u → torsionNumerator K u≠0
  finiteContacts : {s ∈ Ioo a (a+1) | contact K a s}.Finite

structure RegressionHit {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t) where
  u : ℝ
  inTurn : u∈Icc a (a+1)
  z : ℝ
  offAnchor : z≠0
  onLine : K.curve u=edge (K.curve a) (K.curve t) z
  focal : FocalCoordinate K R.endpoint a z
  branch : TrackedHit R u z
  frame : TangentJetFrame K u
  c : ℝ → ℝ
  analytic : AnalyticAt ℝ c a
  nonzero : c a≠0
  tangentLine : ∀ᶠ s in 𝓝 a, K.curve s=K.curve (branch.g s)+c s • deriv K.curve (branch.g s)
  moving : deriv branch.g a≠0
  anchorJet : frame.frame (deriv K.curve a) 1=c a*deriv branch.g a ∧ frame.frame (deriv K.curve a) 2=0

noncomputable def FixedFocalHits {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t) : Prop :=
  ∀ u ∈ Icc a (a+1), ∀ z, K.curve u=edge (K.curve a) (K.curve t) z →
    FocalCoordinate K R.endpoint a z → ∃ P : TrackedHit R u z,
      (∀ᶠ s in 𝓝 a, P.g s=u) ∧ vertexDet K (a,u)≠0

private theorem focal_alternatives {K : AnalyticKnot} {a t : ℝ} (data : ContactRuling K a t)
    (ex : Exposed K a) (np : ¬LiesInPlane K) :
    Nonempty (RegressionHit data.tracking) ∨ FixedFocalHits data.tracking := by
  let R := data.tracking
  by_cases has : ∃ u ∈ Icc a (a+1), ∃ z, K.curve u=edge (K.curve a) (K.curve t) z ∧
      FocalCoordinate K R.endpoint a z ∧ ∃ c : ℝ, deriv K.curve u=c • (K.curve t-K.curve a)
  · obtain ⟨u,hu,z,hit,foc,d,along⟩ := has
    have dz : d≠0 := by intro eq; rw [eq,zero_smul] at along; exact K.regular u along
    have zn : z≠0 := by
      rintro rfl
      obtain ⟨c,h⟩ := foc
      simp only [lineVelocity,sub_zero,one_smul,zero_smul,add_zero,R.atAnchor] at h
      apply (data.anchor.ne_zero (1:Fin 2)) (by
        by_cases nz : c=0
        · rw [nz,zero_smul] at h; exact h
        · exact False.elim ((linearIndependent_fin2.mp data.anchor).2 c⁻¹ (by
            change c⁻¹ • deriv K.curve a=K.curve t-K.curve a
            rw [h,smul_smul,inv_mul_cancel₀ nz,one_smul])))
    have offset : K.curve u-K.curve a=z • (K.curve t-K.curve a) := by rw [hit]; unfold edge; module
    have ne : K.curve u ≠ K.curve a := fun eq => (smul_ne_zero zn (sub_ne_zero.mpr data.distinct))
      (offset.symm.trans (sub_eq_zero.mpr eq))
    have tangent : endpointTangent K a u := ⟨z/d,by rw [along,smul_smul,div_mul_cancel₀ _ dz,offset]⟩
    obtain ⟨frame⟩ := tangent_jet_frame K u (data.torsion u hu tangent)
    obtain ⟨P⟩ := R.hit hit
    obtain ⟨c,ac,nc,inc,sp,jet⟩ := P.regression ex ne frame ⟨d,along⟩
    exact .inl ⟨⟨u,hu,z,zn,hit,foc,P,frame,c,ac,nc,inc,sp,jet⟩⟩
  · right
    intro u hu z hit foc
    obtain ⟨P⟩ := R.hit hit
    have fixed := P.stationary_at_focus foc (fun p => has ⟨u,hu,z,hit,foc,p⟩)
    exact ⟨P,fixed,P.stationary_transverse np fixed⟩

inductive ContactCase (K : AnalyticKnot) (a t i : ℝ) where
  | single (data : ContactRuling K a t) (only : ∀ j ∈ physicalSites K a t, j=i)
  | nondevelopable (data : ContactRuling K a t) (multiple : ∃ j ∈ physicalSites K a t, j≠i)
      (rank : rulingDet K data.tracking.endpoint a≠0)
      (regular : ∀ x, ¬FocalCoordinate K data.tracking.endpoint a x)
  | developableWithoutMovingFocus (data : ContactRuling K a t) (multiple : ∃ j ∈ physicalSites K a t, j≠i)
      (rank : rulingDet K data.tracking.endpoint a=0) (vertices : FixedFocalHits data.tracking)
  | developableWithMovingFocus (data : ContactRuling K a t) (multiple : ∃ j ∈ physicalSites K a t, j≠i)
      (rank : rulingDet K data.tracking.endpoint a=0) (focus : RegressionHit data.tracking)

theorem classified_loss_with_anchor_choice (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (skip : Set ℝ) (choose : AnchorChoice K skip) :
    ∃ a t i : ℝ, a∈Ico (0:ℝ) 1 ∧ a∉skip ∧ Exposed K a ∧ contact K a t ∧
      i∈physicalSites K a t ∧ LossAtAllScales K a t i ∧ Nonempty (ContactCase K a t i) := by
  classical
  let np := nonplanar_of_knotted K knotted
  obtain ⟨bad,count,track⟩ := generic_full_line_tracking K
  obtain ⟨flat,fin,torsion⟩ := generic_tangent_torsion K np
  obtain ⟨a,ha,out,ex,finite,fans,t,turn,ct,i,hi,loss,all,_,_⟩ :=
    selected_loss_with_line_data_with_choice K knotted (skip ∪ (bad ∪ flat)) (choose.union_countable (count.union fin.countable))
  have ne := Cap.distinct_anchor K ha turn
  obtain ⟨R⟩ := track a (fun h => out (.inr (.inl h))) t ne turn ct finite
  have anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a] := by
    apply linearIndependent_fin2.mpr
    refine ⟨K.regular a,?_⟩
    intro k eq
    apply PhysicalWall.exposed_no_tangent_secant ex ne k
    change k • deriv K.curve a=K.curve t-K.curve a at eq
    rw [eq]; abel
  let data : ContactRuling K a t := ⟨R,ne,anchor,all,fans,torsion a ha (fun h => out (.inr (.inr h))),finite⟩
  refine ⟨a,t,i,ha,fun h => out (.inl h),ex,ct,hi,loss,?_⟩
  by_cases single : ∀ j ∈ physicalSites K a t, j=i
  · exact ⟨.single data single⟩
  push_neg at single
  by_cases dev : rulingDet K R.endpoint a=0
  · rcases focal_alternatives data ex np with focus|fixed
    · exact ⟨.developableWithMovingFocus data single dev focus.some⟩
    · exact ⟨.developableWithoutMovingFocus data single dev fixed⟩
  · exact ⟨.nondevelopable data single dev (R.no_focus_of_rank_three dev)⟩

theorem classified_loss_of_counterexample (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (_noHex : ¬HasTrefoilHexagon K) :
    ∃ a t i : ℝ, a∈Ico (0:ℝ) 1 ∧ Exposed K a ∧ contact K a t ∧
      i∈physicalSites K a t ∧ LossAtAllScales K a t i ∧ Nonempty (ContactCase K a t i) := by
  obtain ⟨a,t,i,ha,_,ex,ct,hi,loss,cases⟩ := classified_loss_with_anchor_choice K knotted ∅ (.of_countable K countable_empty)
  exact ⟨a,t,i,ha,ex,ct,hi,loss,cases⟩

end
end Trefoil.OneHole.Extraction
