import TrexagonCompat
import TrexagonProofBlocks
import Trefoil.ClassifiedPhysicalCube
import SourceLateralGerms
import StationaryConeGerms

namespace Trefoil.OneHole.Extraction
open Set Filter Cone
open scoped Topology
open private triple_independent from Trefoil.TangentRulingJets
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

private theorem vertexDet_chord {u z : ℝ}
    (hit : K.curve u = edge (K.curve a) (K.curve t) z) :
    vertexDet K (a,u) = -z * binormalForm (K.curve t-K.curve a) (deriv K.curve a) (deriv K.curve u) := by
  unfold vertexDet
  rw [hit]
  simp [binormalForm,edge]
  ring

theorem ContactRuling.stationary_line_transverse (D : ContactRuling K a t)
    (fixed : FixedFocalHits D.tracking) {u z : ℝ} (time : u ∈ Icc a (a+1))
    (hit : K.curve u = edge (K.curve a) (K.curve t) z) :
    LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve u] := by
  obtain ⟨P⟩ := D.tracking.hit hit
  have noParallel : ¬ ∃ c : ℝ, deriv K.curve u = c • (K.curve t-K.curve a) := by
    rintro ⟨c,along⟩
    obtain ⟨_,_,nonzero⟩ := fixed u time z hit (P.focal_of_parallel ⟨c,along⟩)
    apply nonzero
    have self (v w : Space) : binormalForm v w v=0 := by unfold binormalForm; simp; ring
    rw [vertexDet_chord hit,along,map_smul,self]
    simp
  apply linearIndependent_fin2.mpr
  refine ⟨K.regular u,?_⟩
  intro k eq
  change k • deriv K.curve u = K.curve t - K.curve a at eq
  have nk : k ≠ 0 := fun zero => D.distinct (sub_eq_zero.mp (by simpa [zero] using! eq.symm))
  apply noParallel
  exact ⟨k⁻¹,by rw [←eq,smul_smul,inv_mul_cancel₀ nk,one_smul]⟩

theorem ContactRuling.stationary_lateral_tangent (D : ContactRuling K a t)
    (rank : rulingDet K D.tracking.endpoint a=0) {u x : ℝ}
    (hit : K.curve u=edge (K.curve a) (K.curve t) x)
    (ordinary : ¬FocalCoordinate K D.tracking.endpoint a x) :
    ∃ h k : ℝ, h ≠ 0 ∧ deriv K.curve u=h • deriv K.curve a+k • (K.curve t-K.curve a) := by
  obtain ⟨P⟩ := D.tracking.hit hit
  obtain ⟨moving,transverse⟩ := P.lateral ordinary
  obtain ⟨c,m,velocity⟩ := D.tracking.developable_velocity D.anchor rank
  have v := P.velocity
  rw [velocity,add_assoc,←add_smul] at v
  have eq := congrArg (fun y : Space => (deriv P.g a)⁻¹ • y) v
  simp only [smul_smul,inv_mul_cancel₀ moving,one_smul,smul_add] at eq
  refine ⟨_,_,?_,eq⟩
  intro zero
  rw [zero,zero_smul,zero_add] at eq
  exact transverse ⟨_,eq⟩

theorem ContactRuling.stationary_vertex_frame (D : ContactRuling K a t)
    (rank : rulingDet K D.tracking.endpoint a=0) (fixed : FixedFocalHits D.tracking)
    {u p : ℝ} (hu : u ∈ Icc a (a+1)) (hit : K.curve u=edge (K.curve a) (K.curve t) p)
    (focal : FocalCoordinate K D.tracking.endpoint a p) :
    ∃ F : Space ≃ᵃ[ℝ] Space,
      (∀ x : ℝ, F (edge (K.curve a) (K.curve t) x) = toSpace (x,0,0)) ∧
      Nonempty (ApexHit (affineKnot K F) u p) ∧
      ∀ s x : ℝ, K.curve s=edge (K.curve a) (K.curve t) x → x ≠ p →
        deriv (affineKnot K F).curve s 1 ≠ 0 ∧ deriv (affineKnot K F).curve s 2 = 0 := by
  obtain ⟨_,_,out⟩ := fixed u hu p hit focal
  let v : Fin 3 → Space := ![K.curve t-K.curve a,deriv K.curve a,deriv K.curve u]
  have det : binormalForm (v 0) (v 1) (v 2) ≠ 0 := by
    intro zero
    apply out
    rw [vertexDet_chord hit,show binormalForm (K.curve t-K.curve a) (deriv K.curve a) (deriv K.curve u)=0 from zero,mul_zero]
  have ind : LinearIndependent ℝ v := triple_independent det
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L : Space ≃L[ℝ] (Fin 3 → ℝ) := basis.equivFunL
  have coord (i j : Fin 3) : L (v i) j = if i=j then 1 else 0 := by
    rw [←bv]
    change basis.repr (basis i) j = _
    simp [Finsupp.single_apply]
  let F := focalNormalFrame L (K.curve a)
  let J := affineKnot K F
  have edgeCoord (x : ℝ) : F (edge (K.curve a) (K.curve t) x)=toSpace (x,0,0) := by
    have offset : edge (K.curve a) (K.curve t) x-K.curve a=x • v 0 := by change _ = x • (K.curve t-K.curve a); unfold edge; module
    rw [show F = focalNormalFrame L (K.curve a) from rfl,focalNormalFrame_apply,offset,map_smul]
    ext j
    fin_cases j <;> simp [toSpace,Pi.smul_apply,coord]
  have atApex : J.curve u=toSpace (p,0,0) := (congrArg F hit).trans (edgeCoord p)
  have derivative := (focalNormalFrame_derivatives K L (K.curve a)).1
  have vert : deriv J.curve u 2 = -2 := by
    change deriv (affineKnot K (focalNormalFrame L (K.curve a))).curve u 2 = _
    rw [derivative]
    change -2 * L (v 2) 2 = _
    simp [coord]
  have slope := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).hasFDerivAt.comp_hasDerivAt u
    (J.analytic u trivial).differentiableAt.hasDerivAt
  have apex := apexHit_of_vertical_derivative J u p (-2)
    (congrArg (fun q : Space => q 0) atApex) (congrArg (fun q : Space => q 1) atApex)
    (congrArg (fun q : Space => q 2) atApex) (vert ▸ slope) (by norm_num)
  refine ⟨F,edgeCoord,⟨apex⟩,?_⟩
  intro s x h different
  have ordinary : ¬FocalCoordinate K D.tracking.endpoint a x :=
    fun atX => different (D.tracking.unique_focus D.anchor x p atX focal)
  obtain ⟨h,k,nh,tangent⟩ := D.stationary_lateral_tangent rank h ordinary
  change deriv (affineKnot K (focalNormalFrame L (K.curve a))).curve s 1 ≠ 0 ∧
    deriv (affineKnot K (focalNormalFrame L (K.curve a))).curve s 2 = 0
  rw [derivative]
  dsimp only
  rw [show deriv K.curve s = h • v 1 + k • v 0 from tangent,map_add,map_smul,map_smul]
  change (h * L (v 1) 1 + k * L (v 0) 1) ≠ 0 ∧ -2 * (h * L (v 1) 2 + k * L (v 0) 2) = 0
  simp [coord,nh]

theorem ContactRuling.stationary_retained_alternatives (D : ContactRuling K a t)
    (rank : rulingDet K D.tracking.endpoint a=0) (fixed : FixedFocalHits D.tracking)
    (turn : t ∈ Ioo a (a+1)) :
    (∀ s ∈ Ioc a t, ∀ x ∈ Ioc (0:ℝ) 1,
      K.curve s = edge (K.curve a) (K.curve t) x →
      ¬FocalCoordinate K D.tracking.endpoint a x) ∨
    ∃ (c p : ℝ) (F : Space ≃ᵃ[ℝ] Space),
      ((c=t ∧ p=1) ∨ (c∈physicalSites K a t ∧ p∈Ioo (0:ℝ) 1)) ∧
      K.curve c = edge (K.curve a) (K.curve t) p ∧ FocalCoordinate K D.tracking.endpoint a p ∧
      (∀ x : ℝ, F (edge (K.curve a) (K.curve t) x) = toSpace (x,0,0)) ∧
      Nonempty (ApexHit (affineKnot K F) c p) ∧
      (∀ s ∈ Ioc a t, ∀ x, K.curve s = edge (K.curve a) (K.curve t) x →
        (FocalCoordinate K D.tracking.endpoint a x ↔ s=c)) ∧
      ∀ s x : ℝ, K.curve s=edge (K.curve a) (K.curve t) x → x ≠ p →
        deriv (affineKnot K F).curve s 1 ≠ 0 ∧ deriv (affineKnot K F).curve s 2 = 0 := by
  classical
  by_cases retained : ∃ c ∈ Ioc a t, ∃ p ∈ Ioc (0:ℝ) 1,
      K.curve c = edge (K.curve a) (K.curve t) p ∧ FocalCoordinate K D.tracking.endpoint a p
  swap
  · exact .inl (fun s hs x hx hit atX => retained ⟨s,hs,x,hx,hit,atX⟩)
  obtain ⟨c,hc,p,hp,hit,focal⟩ := retained
  obtain ⟨F,onLine,model,lateral⟩ := D.stationary_vertex_frame rank fixed
    ⟨hc.1.le,hc.2.trans turn.2.le⟩ hit focal
  have inj {s r : ℝ} (hs : s∈Ioc a t) (hr : r∈Ioc a t) (same : K.curve s=K.curve r) : s=r := by
    rcases lt_trichotomy s r with lt|eq|gt
    · exact (curve_distinct_short K lt (by linarith [hs.1,hr.2,turn.2]) same.symm).elim
    · exact eq
    · exact (curve_distinct_short K gt (by linarith [hs.2,hr.1,turn.2]) same).elim
  have axisInj {x y : ℝ} (h : edge (K.curve a) (K.curve t) x = edge (K.curve a) (K.curve t) y) : x=y := by
    have coords := congrArg F h
    rw [onLine,onLine] at coords
    exact congrArg (fun v : Space => v 0) coords
  have terminal : K.curve t=edge (K.curve a) (K.curve t) 1 := by simp [edge]
  have atEnd : c=t ↔ p=1 :=
    ⟨fun eq => axisInj (hit.symm.trans (eq ▸ terminal)),
      fun eq => inj hc ⟨turn.1,le_rfl⟩ (hit.trans (eq ▸ terminal.symm))⟩
  refine .inr ⟨c,p,F,?_,hit,focal,onLine,model,?_,lateral⟩
  · by_cases eq : c=t
    · exact .inl ⟨eq,atEnd.mp eq⟩
    · have loc : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,lt_of_le_of_ne hp.2 (atEnd.not.mp eq)⟩
      exact .inr ⟨⟨⟨hc.1,lt_of_le_of_ne hc.2 eq⟩,p,loc,hit⟩,loc⟩
  · intro s hs x hx
    constructor
    · intro atX
      have eq := D.tracking.unique_focus D.anchor x p atX focal
      exact inj hs hc (hx.trans (eq ▸ hit.symm))
    · rintro rfl
      exact (axisInj (hx.symm.trans hit)).symm ▸ focal

end
end Trefoil.OneHole.Extraction
