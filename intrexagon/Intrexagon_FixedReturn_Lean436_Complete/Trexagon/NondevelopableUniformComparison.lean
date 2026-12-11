import TrexagonCompat
import NondevelopableUniformVariation
import NondevelopableUniformCollars
import NondevelopableUniformOutside
import NondevelopableUniformBoundary
import NondevelopableUniformCoincidences
import ResidualSmallPerturbation

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Filter Metric GraphMetric CylinderGluing
open scoped Topology NNReal
open private elbow_small from NondevelopableComparisonTangle
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

theorem uniform_shortcut_comparison (ab : a<d) (short : U<L+1)
    (lower : L≤a) (upper : d<U) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), AmbientIsotopic (shortcut K a (d+h))
      (B.resolution E (fun _ => decide (0<h))) := by
  classical
  letI : Fintype (WallData.Site (K:=K) (a:=a) (d:=d)) :=
    Fintype.ofEquiv (Fin E.n) E.source
  obtain ⟨C⟩ := B.two_face_collars
  obtain ⟨M,base_lipschitz⟩ := B.baseExterior_lipschitz E
  obtain ⟨δ,positive,glue⟩ := glue_finite_cylinders
    (B.baseExterior E) (fun j => (B.data j).model.box) (fun _ => 0) (fun _ => 1)
    (fun _ => zero_lt_one) B.disjoint (B.baseExterior_edgeMetric E ab)
    (B.baseExterior_faceMetric E ab short lower upper.le) (η:=1) zero_lt_one
  obtain ⟨c,cp,cs,b,bp,residual_control⟩ :=
    residual_small_perturbation (X:=Time) (E:=Space) M positive
  let ε : ℝ≥0 := min b (Real.toNNReal (δ/2))
  have ep : 0<ε := lt_min bp (Real.toNNReal_pos.mpr (half_pos positive))
  have eb : ε≤b := min_le_left ..
  have ed : (ε:ℝ)≤δ/2 := by
    exact (NNReal.coe_le_coe.mpr (min_le_right ..)).trans_eq
      (Real.coe_toNNReal _ (half_pos positive).le)
  filter_upwards [
      (C.boundary_motion cp cs (half_pos positive)).filter_mono nhdsWithin_le_nhds,
      (B.movingExterior_variation E ep).filter_mono nhdsWithin_le_nhds,
      C.local_comparison,
      (B.movingExterior_outside E ab short lower upper).filter_mono nhdsWithin_le_nhds,
      (B.baseExterior_boundary_labels E ab short lower upper.le).filter_mono nhdsWithin_le_nhds,
      (B.shortcut_trace_decomposition E ab).filter_mono nhdsWithin_le_nhds]
    with h collar variation local_moves outside boundary trace
  obtain ⟨J,jc,ji,jstart,jbound,jlip,jformula⟩ := collar
  let residual (i : ExteriorIndex E) (s : Time) := (J 1).symm (B.movingExterior E h i s)
  have estimates (i : ExteriorIndex E) :
      (∀ s, ‖residual i s-B.baseExterior E i s‖≤δ) ∧
      LipschitzWith (Real.toNNReal δ) (fun s => residual i s-B.baseExterior E i s) := by
    exact residual_control (J 1) jlip
      (fun X => by simpa only [dist_eq_norm] using! jbound 1 X)
      (B.baseExterior E i) (B.movingExterior E h i) (base_lipschitz i)
      ((variation i).2.weaken eb) (fun s => ((variation i).1 s).trans ed)
  have matching (i j : ExteriorIndex E) (s t : Time)
      (eq : B.baseExterior E i s=B.baseExterior E j t) : residual i s=residual j t :=
    congrArg (J 1).symm (B.movingExterior_preserves_coincidences E ab h i j s t eq)
  have endpoints (i : ExteriorIndex E) (e : Time) (ends : e=0 ∨ e=1)
      (j : WallData.Site (K:=K) (a:=a) (d:=d))
      (inside : B.baseExterior E i e∈F.solidBox (B.data j)) :
      residual i e=B.baseExterior E i e := by
    obtain ⟨v,face,source|returned⟩ := boundary i e ends j inside
    · apply (J 1).symm_apply_eq.mpr
      change B.movingExterior E h i e=(J 1) (B.baseExterior E i e)
      rw [source.1,source.2,jformula j v _ ((B.data j).model.source_inside v).le,
        C.imagePoint_source_face j h v face]
    · apply (J 1).symm_apply_eq.mpr
      change B.movingExterior E h i e=(J 1) (B.baseExterior E i e)
      rw [returned.1,returned.2,jformula j v 0 (by norm_num),
        C.imagePoint_return_face j h v face]
  let p₀ (j : WallData.Site (K:=K) (a:=a) (d:=d)) :=
    elbow ((B.data j).model.first 0) 0 ((B.data j).model.first 1)
  let q₀ (_j : WallData.Site (K:=K) (a:=a) (d:=d)) :=
    elbow 0 (turnMark (decide (0<h))) 0
  have reference_inside (j : WallData.Site (K:=K) (a:=a) (d:=d)) (u : Time) :
      ‖p₀ j u‖≤1 ∧ ‖q₀ j u‖≤1 := by
    have turn : ‖turnMark (decide (0<h))‖<1 := by
      by_cases pos : 0<h <;> norm_num [turnMark,pos,norm_div]
    exact ⟨(elbow_small ((B.data j).model.source_inside 0) (by norm_num)
      ((B.data j).model.source_inside 1) u).le,
      (elbow_small (by norm_num) turn (by norm_num) u).le⟩
  have collar_marks (j : WallData.Site (K:=K) (a:=a) (d:=d)) (u : Time) :
      J 1 (strand (B.data j).model.box 0 1 (p₀ j) u)=
          strand (B.data j).model.box 0 1 (C.screenImage j h (p₀ j)) u ∧
      J 1 (strand (B.data j).model.box 0 1 (q₀ j) u)=
          strand (B.data j).model.box 0 1 (C.screenImage j h (q₀ j)) u := by
    constructor
    · simpa only [strand,slabPoint,sub_zero,mul_one,one_mul,zero_add] using!
        jformula j u (p₀ j u) (reference_inside j u).1
    · simpa only [strand,slabPoint,sub_zero,mul_one,one_mul,zero_add] using!
        jformula j u (q₀ j u) (reference_inside j u).2
  obtain ⟨H,forward,backward,start,_,_,image⟩ := glue J jc ji jstart
    (B.movingExterior E h) (fun i s => (estimates i).1 s)
    (fun i s t => by
      have bound := (estimates i).2.dist_le_mul s t
      simpa only [Real.coe_toNNReal _ positive.le,Subtype.dist_eq,Real.dist_eq] using! bound)
    matching endpoints p₀ q₀
    (fun j => C.screenImage j h (p₀ j)) (fun j => C.screenImage j h (q₀ j))
    (fun j => (B.data j).model.first) (fun j => B.faceScreen j h)
    reference_inside
    (fun j u => ⟨((local_moves j).1 u).1.le,((local_moves j).1 u).2.le⟩)
    collar_marks (fun j => (local_moves j).2) outside
  have actual : AmbientIsotopic (B.resolution E (fun _ => decide (0<h)))
      (shortcut K a (d+h)) := by
    refine ⟨H,forward,backward,start,?_⟩
    rw [trace]
    exact image
  exact actual.symm

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
