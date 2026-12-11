import TrexagonCompat
import TrexagonDirectPhysicalFamily
import TrexagonDirectChartCalculus
import NondevelopableComparisonWall

namespace Trefoil.OneHole.Extraction
open Set Filter Nondevelopable
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem ChordHeightSite.parameter_derivatives (C : ChordHeightSite K a t i)
    {p : ℝ} (hp : p ∈ Ioo 0 1) (hit : K.curve i = edge (K.curve a) (K.curve t) p) :
    DifferentiableAt ℝ C.source t ∧ DifferentiableAt ℝ C.fraction t ∧ C.fraction t=p := by
  classical
  let v : Fin 3 → Space := ![K.curve t-K.curve a,deriv K.curve i,C.normal]
  let B := basisOfLinearIndependentOfCardEqFinrank C.transverse
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let L := B.equivFunL
  have bv : (B : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have coord (j k : Fin 3) : L (v j) k = if j=k then 1 else 0 := by
    rw [←bv]; change B.repr (B j) k=_; simp [Finsupp.single_apply]
  let c (k : Fin 3) (s : ℝ) := L (K.curve s-K.curve a) k
  let φ (k : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) k : (Fin 3 → ℝ) →L[ℝ] ℝ).comp L.toContinuousLinearMap
  have an (k : Fin 3) (s : ℝ) : AnalyticAt ℝ (c k) s :=
    ((φ k).analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)
  have ct (k : Fin 3) : c k t = if 0=k then 1 else 0 := coord 0 k
  have ci (k : Fin 3) : c k i = p*(if 0=k then 1 else 0) := by
    have eq : K.curve i-K.curve a=p • v 0 := by rw [hit]; dsimp [v,edge]; module
    simp only [c,eq,map_smul,Pi.smul_apply,smul_eq_mul,coord]
  have grad : HasDerivAt (c 1) 1 i := by
    have d := (φ 1).hasFDerivAt.comp_hasDerivAt i ((K.analytic i trivial).differentiableAt.hasDerivAt.sub_const (K.curve a))
    convert! d using 1
    exact (coord 1 1).symm
  have xi : c 0 i ≠ 0 := by simpa [ci] using! hp.1.ne'
  have xt : c 0 t ≠ 0 := by simp [ct]
  have equations : ∀ᶠ s in 𝓝 t,
      c 0 (C.source s)=C.fraction s*c 0 s ∧ c 1 (C.source s)=C.fraction s*c 1 s := by
    filter_upwards [C.contacts] with s hs
    have eq : (K.curve (C.source s)-K.curve a) + C.height s • v 2 =
        C.fraction s • (K.curve s-K.curve a) := by
      have h := hs.2.2.1
      dsimp [v,edge] at h ⊢
      linear_combination (norm := module) h
    have part (k : Fin 3) := congrArg (fun X : Space => L X k) eq
    constructor
    · simpa [c,map_add,map_smul,coord] using! part 0
    · simpa [c,map_add,map_smul,coord] using! part 1
  have fr : C.fraction t=p := by simpa [C.source_at,ct,ci] using! equations.self_of_nhds.1.symm
  have dates := Trefoil.DirectCalculus.projected_parameters (c 0) (c 1) C.source C.fraction
    (an 0) (an 1) xi xt (by simp [ci]) (by simp [ct]) grad C.source_limit
    equations (C.contacts.mono fun _ h => h.2.1.1)
  exact ⟨dates.1,dates.2,fr⟩

theorem ChordHeightSite.wall_height_derivative (F : WallData K a t)
    (C : ChordHeightSite K a t i) (hi : i∈physicalSites K a t) :
    let p := F.x i
    let ν := F.coord 2 C.normal-p*F.coord 1 C.normal
    HasDerivAt (fun s => ν*C.height s) (p*F.endSpeed*(1-p)) t := by
  let p := F.x i
  let φ : Space →L[ℝ] ℝ := F.coord 2 - p • F.coord 1
  let h (s : ℝ) := F.site 2 s-p*F.site 1 s
  have form (s : ℝ) : φ (K.curve s-K.curve a)=h s := rfl
  obtain ⟨du,df,ft⟩ := C.parameter_derivatives (F.frac i hi) (F.hit i hi)
  have d (s : ℝ) : HasDerivAt h (deriv (F.site 2) s-p*deriv (F.site 1) s) s :=
    ((F.site_smooth 2).differentiable (by norm_num)).differentiableAt.hasDerivAt.sub
      (((F.site_smooth 1).differentiable (by norm_num)).differentiableAt.hasDerivAt.const_mul p)
  have ti := F.toRulingFrame.tangent_coordinates (F.tangent i hi)
  have tt := F.toRulingFrame.tangent_coordinates F.endTangent
  have hitEnd := F.toRulingFrame.hit_coordinates (j:=t) (p:=1) (by simp [edge])
  have zero : h t=0 := by simp [h,hitEnd.2.1,hitEnd.2.2]
  have di : HasDerivAt h 0 (C.source t) := by
    rw [C.source_at]
    convert! d i using 1
    rw [ti.1,ti.2]; change 0=p*F.speed i-p*F.speed i; ring
  have dt : HasDerivAt h (F.endSpeed*(1-p)) t := by
    convert! d t using 1
    rw [tt.1,tt.2]; ring
  have stored : (fun s => φ C.normal * C.height s) =ᶠ[𝓝 t]
      (fun s => C.fraction s*h s-h (C.source s)) := by
    filter_upwards [C.contacts] with s hs
    have eq : (K.curve (C.source s)-K.curve a)+C.height s • C.normal =
        C.fraction s • (K.curve s-K.curve a) := by
      have h := hs.2.2.1
      dsimp [edge] at h; linear_combination (norm := module) h
    have image := congrArg φ eq
    simp only [map_add,map_smul,smul_eq_mul,form] at image
    linarith only [image, mul_comm (C.height s) (φ C.normal)]
  exact Trefoil.DirectCalculus.measured_height h C.source C.fraction C.height du df
    C.source_at ft zero (C.source_at ▸ di) dt stored

theorem ChordHeightSite.wall_height_side (F : WallData K a t)
    (C : ChordHeightSite K a t i) (hi : i∈physicalSites K a t) :
    let ν := F.coord 2 C.normal-F.x i*F.coord 1 C.normal
    ∀ᶠ s in 𝓝[≠] t, 0 < (s-t)*(F.endSpeed*(ν*C.height s)) := by
  apply physical_side_sign (F.frac i hi) F.endNonzero
  · simp [C.height_at]
  · exact C.wall_height_derivative F hi

end
end Trefoil.OneHole.Extraction
