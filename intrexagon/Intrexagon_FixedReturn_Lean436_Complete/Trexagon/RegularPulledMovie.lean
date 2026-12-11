import TrexagonCompat
import RegularPulledReturn
import RegularScaledSupport

namespace Trefoil.Cone
open Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

def innerLeft (ζ : ℝ) (hζ : ζ∈Ioo (0:ℝ) (1/2)) : Time :=
  ⟨ζ/2,by linarith [hζ.1],by linarith [hζ.2]⟩

def innerRight (ζ : ℝ) (hζ : ζ∈Ioo (0:ℝ) (1/2)) : Time :=
  ⟨1-ζ/2,by linarith [hζ.2],by linarith [hζ.1]⟩

private theorem normal_symm_chart (shear L R : ℝ) (gap : L<R) (z : ℝ) (w : ℂ) :
    normalProjection ((sourceSlabChart shear L R gap).symm (z,w))=w := by
  apply Complex.ext <;> rfl

private theorem coordinate_symm_chart (shear L R : ℝ) (gap : L<R) (z : ℝ) (w : ℂ) :
    ((sourceSlabChart shear L R gap).symm (z,w)) 0+
      shear*((sourceSlabChart shear L R gap).symm (z,w)) 1=L+(R-L)*z := by
  simp [sourceSlabChart]

theorem actual_pulled_graph_movie
    (B : LateralGraphBox K i) (a l r k ε ζ ρ : ℝ)
    (hζ : ζ∈Ioo (0:ℝ) (1/2)) (hρ : 0<ρ)
    (anchor : K.curve a=0) (initialFront : 0<B.front l)
    (H : Time → Space ≃ₜ Space)
    (inverseContinuous : Continuous (fun v : Time × Space => (H v.1).symm v.2))
    (fixedEnds : ∀ u, H u (K.curve (B.source (innerLeft ζ hζ)))=
      K.curve (B.source (innerLeft ζ hζ)) ∧
      H u (K.curve (B.source (innerRight ζ hζ)))=K.curve (B.source (innerRight ζ hζ)))
    (raw : ∀ v : Time × Time,
      B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)∈Ioo (0:ℝ) 1 ∧
      B.chart (edge (K.curve a) (K.curve ((1-v.1.val)*l+v.1.val*r))
        (B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)))=
          (v.2.val,B.returnMovie l r v))
    (chord : ∀ u f, f∈Icc (0:ℝ) 1 →
      H u (edge (K.curve a) (K.curve l) f)=
        edge (K.curve a) (K.curve ((1-u.val)*l+u.val*r)) f)
    (separated : ∀ v : Time × Time, B.sourceGraph v.2≠B.bumpedReturnMovie l r k ε ζ v)
    (sourceMono : ∀ u, StrictMonoOn (fun s => B.observation ((H u).symm (K.curve s)))
      (Icc B.l B.r))
    (returnMono : ∀ u, StrictMonoOn (fun z =>
      B.observation ((H u).symm (B.repairedSpatial l r k ε ζ u z))) (Icc (0:ℝ) 1))
    (coordinateSmall : ∀ v : Time × Time,
      |B.observation ((H v.1).symm (B.repairPoint l r k ε ζ v))-
      B.observation (B.repairPoint l r k ε ζ v)| < (B.R-B.L)*ζ/4)
    (sourceInside : ∀ u s, s∈Icc B.l B.r → ‖normalProjection ((H u).symm (K.curve s))‖<ρ)
    (returnInside : ∀ v : Time × Time,
      ‖normalProjection ((H v.1).symm (B.repairPoint l r k ε ζ v))‖<ρ) :
    ∃ M : RegularResolution.GraphMovie,
      M.box=((sourceSlabChart B.shear
        (B.L+(B.R-B.L)*(ζ/2)) (B.L+(B.R-B.L)*(1-ζ/2))
          (by nlinarith [B.gap,hζ.2])).trans (normalRescale ρ hρ)).symm ∧
      (∀ u, RegularResolution.graphStrand M.box (fun z => M.p (u,z))=
        (H u).symm '' (K.curve '' Icc
          (B.source (innerLeft ζ hζ)).val (B.source (innerRight ζ hζ)).val)) ∧
      (∀ z : Time, M.q (0,z)=M.q (1,z)) ∧
      (∀ u z : Time, u=0 ∨ u=1 → M.box (z.val,M.q (u,z))=
        ((B.L+(B.R-B.L)*(ζ/2)+
          ((B.L+(B.R-B.L)*(1-ζ/2))-(B.L+(B.R-B.L)*(ζ/2)))*z.val)/B.front l) • K.curve l) := by
  let α := innerLeft ζ hζ
  let β := innerRight ζ hζ
  let s₀ := (B.source α).val
  let s₁ := (B.source β).val
  let L := B.L+(B.R-B.L)*(ζ/2)
  let R := B.L+(B.R-B.L)*(1-ζ/2)
  have ab : α<β := by change ζ/2<1-ζ/2; linarith [hζ.2]
  have interval : s₀<s₁ := B.source_parameter_strictMono ab
  have gap : L<R := by dsimp [L,R]; nlinarith [B.gap,hζ.2]
  have subset : Icc s₀ s₁⊆Icc B.l B.r :=
    Icc_subset_Icc (B.source α).property.1 (B.source β).property.2
  let P (u : Time) (s : ℝ) := (H u).symm (K.curve s)
  let Q (u : Time) (z : ℝ) := (H u).symm (B.repairedSpatial l r k ε ζ u z)
  have fixedP (u : Time) : P u s₀=K.curve s₀ ∧ P u s₁=K.curve s₁ := by
    constructor
    · apply (H u).injective
      rw [Homeomorph.apply_symm_apply,(fixedEnds u).1]
    · apply (H u).injective
      rw [Homeomorph.apply_symm_apply,(fixedEnds u).2]
  have ends (u : Time) : P u s₀ 0+B.shear*P u s₀ 1=L ∧
      P u s₁ 0+B.shear*P u s₁ 1=R := by
    rw [(fixedP u).1,(fixedP u).2]
    exact ⟨B.longitudinal α,B.longitudinal β⟩
  have cp : Continuous (fun v : Time × Icc s₀ s₁ => P v.1 v.2) := by
    exact inverseContinuous.comp (continuous_fst.prodMk
      ((continuous_iff_continuousAt.mpr (fun s => (K.analytic s trivial).continuousAt)).comp
        (continuous_subtype_val.comp continuous_snd)))
  have cq : Continuous (fun v : Time × Icc (0:ℝ) 1 => Q v.1 v.2) := by
    exact inverseContinuous.comp
      (continuous_fst.prodMk (B.repairPoint_continuous l r k ε ζ))
  have monoP (u : Time) : StrictMonoOn (fun s => P u s 0+B.shear*P u s 1) (Icc s₀ s₁) :=
    (sourceMono u).mono subset
  have coversQ (u : Time) : Q u 0 0+B.shear*Q u 0 1≤L ∧
      R≤Q u 1 0+B.shear*Q u 1 1 :=
    B.repairPoint_covers_inner_slab l r k ε ζ hζ.1 (H u).symm u
      (fun z => coordinateSmall (u,z))
  obtain ⟨sp,p,csp,pointP,imageP,_⟩ := moving_arc_slab_graph P interval gap cp monoP
    (fun u => ⟨(ends u).1.le,(ends u).2.ge⟩)
  obtain ⟨sq,q,csq,pointQ,imageQ,_⟩ := moving_arc_slab_graph Q zero_lt_one gap cq returnMono coversQ
  have coordP (u z : Time) : B.observation (P u (sp (u,z)))=L+(R-L)*z.val := by
    rw [←pointP]
    exact coordinate_symm_chart B.shear L R gap z.val (p (u,z))
  have coordQ (u z : Time) : B.observation (Q u (sq (u,z)))=L+(R-L)*z.val := by
    rw [←pointQ]
    exact coordinate_symm_chart B.shear L R gap z.val (q (u,z))
  have normalP (u z : Time) : p (u,z)=normalProjection (P u (sp (u,z))) := by
    rw [←pointP,normal_symm_chart]
  have normalQ (u z : Time) : q (u,z)=normalProjection (Q u (sq (u,z))) := by
    rw [←pointQ,normal_symm_chart]
  have apart (v : Time × Time) : p v≠q v := by
    intro eq
    have pointEq : P v.1 (sp v)=Q v.1 (sq v) :=
      (pointP v.1 v.2).symm.trans ((congrArg (fun w =>
        (sourceSlabChart B.shear L R gap).symm (v.2.val,w)) eq).trans (pointQ v.1 v.2))
    have physical := (H v.1).symm.injective pointEq
    change K.curve (sp v)=B.chart.symm ((sq v).val,B.bumpedReturnMovie l r k ε ζ (v.1,sq v)) at physical
    obtain ⟨z,hz⟩ := B.source.surjective ⟨sp v,subset (sp v).property⟩
    have zpoint : K.curve (sp v)=K.curve (B.source z) := by rw [hz]
    rw [zpoint] at physical
    have chartEq := congrArg B.chart physical
    rw [B.source_exact,Homeomorph.apply_symm_apply] at chartEq
    have zz : z=(sq v) := Subtype.ext (congrArg Prod.fst chartEq)
    have normals := congrArg Prod.snd chartEq
    rw [zz] at normals
    exact separated (v.1,sq v) normals
  have sourceEnds (u : Time) (z : Time) (hz : z=0 ∨ z=1) : p (u,z)=p (0,z) := by
    rcases hz with rfl|rfl
    · have ep (v : Time) := slab_graph_endpoint P gap v 0 sp p pointP (monoP v) s₀
        (left_mem_Icc.mpr interval.le) (by simpa using! (ends v).1)
      have eu := (ep u).trans (fixedP u).1
      have e0 := (ep 0).trans (fixedP 0).1
      exact congrArg (fun w => normalProjection w) (eu.trans e0.symm) |> fun h => by
        simpa only [normal_symm_chart] using! h
    · have ep (v : Time) := slab_graph_endpoint P gap v 1 sp p pointP (monoP v) s₁
        (right_mem_Icc.mpr interval.le) (by simpa using! (ends v).2)
      have eu := (ep u).trans (fixedP u).2
      have e0 := (ep 0).trans (fixedP 0).2
      exact congrArg (fun w => normalProjection w) (eu.trans e0.symm) |> fun h => by
        simpa only [normal_symm_chart] using! h
  have qRaw (u z : Time)
      (unrepaired : B.bumpedReturnMovie l r k ε ζ (u,sq (u,z))=
        B.returnMovie l r (u,sq (u,z))) :
      Q u (sq (u,z))=((L+(R-L)*z.val)/B.front l) • K.curve l := by
    have eq := B.repairPoint_inverse_on_raw a l r k ε ζ H raw chord (u,sq (u,z)) unrepaired
    change Q u (sq (u,z))=_ at eq
    have cc := coordQ u z
    rw [eq] at cc
    exact eq.trans (B.return_point_of_coordinate anchor initialFront.ne' cc)
  have returnEnds (u : Time) (z : Time) (hz : z=0 ∨ z=1) : q (u,z)=q (0,z) := by
    have atFace (v : Time) : B.bumpedReturnMovie l r k ε ζ (v,sq (v,z))=
        B.returnMovie l r (v,sq (v,z)) := by
      have face : B.observation (Q v (sq (v,z)))=L ∨ B.observation (Q v (sq (v,z)))=R := by
        rw [coordQ]
        rcases hz with rfl|rfl <;> simp
      exact B.repairPoint_inner_face_raw l r k ε ζ hζ.1
        (fun y => (H v).symm y) (v,sq (v,z)) (coordinateSmall (v,sq (v,z))) face
    rw [normalQ,normalQ,qRaw u z (atFace u),qRaw 0 z (atFace 0)]
  let chart := (sourceSlabChart B.shear L R gap).trans (normalRescale ρ hρ)
  let ps : C(Time × Time,ℂ) := ρ⁻¹ • p
  let qs : C(Time × Time,ℂ) := ρ⁻¹ • q
  have scaledPointP (u z : Time) : chart.symm (z.val,ps (u,z))=P u (sp (u,z)) := by
    change (sourceSlabChart B.shear L R gap).symm (z.val,ρ • (ρ⁻¹ • p (u,z)))=_
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,pointP]
  have scaledPointQ (u z : Time) : chart.symm (z.val,qs (u,z))=Q u (sq (u,z)) := by
    change (sourceSlabChart B.shear L R gap).symm (z.val,ρ • (ρ⁻¹ • q (u,z)))=_
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,pointQ]
  have bound (v : Time × Time) : ‖ps v‖<1 ∧ ‖qs v‖<1 := by
    change ‖ρ⁻¹ • p v‖<1 ∧ ‖ρ⁻¹ • q v‖<1
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div]
    rw [normalP,normalQ]
    exact ⟨(div_lt_one hρ).mpr (sourceInside v.1 (sp v) (subset (sp v).property)),
      (div_lt_one hρ).mpr (returnInside (v.1,sq v))⟩
  have rawAt (u z : Time) (hu : u=0 ∨ u=1) : B.bumpedReturnMovie l r k ε ζ (u,sq (u,z))=
      B.returnMovie l r (u,sq (u,z)) :=
    B.bumped_boundary l r k ε hζ.1.le (show (u,sq (u,z))∈Tangle.boxBoundary from by
      rcases hu with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  let M : RegularResolution.GraphMovie := {
    box := chart.symm
    p := ps
    q := qs
    inside := bound
    apart := fun v eq => by
      apply apart v
      have same := congrArg (fun w : ℂ => ρ • w) eq
      change ρ • (ρ⁻¹ • p v)=ρ • (ρ⁻¹ • q v) at same
      simpa only [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul] using! same
    ends := fun z hz u => ⟨congrArg (fun w : ℂ => ρ⁻¹ • w) (sourceEnds u z hz),
      congrArg (fun w : ℂ => ρ⁻¹ • w) (returnEnds u z hz)⟩ }
  refine ⟨M,rfl,?_,?_,?_⟩
  · intro u
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      change chart.symm (z.val,ps (u,z))∈_
      rw [scaledPointP]
      exact ⟨K.curve (sp (u,z)),⟨sp (u,z),(sp (u,z)).property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
      have inSlab : P u s 0+B.shear*P u s 1∈Icc L R := by
        rw [←(ends u).1,←(ends u).2]
        exact ⟨(monoP u).monotoneOn (left_mem_Icc.mpr interval.le) hs hs.1,
          (monoP u).monotoneOn hs (right_mem_Icc.mpr interval.le) hs.2⟩
      have member := (imageP u).symm ▸ (show P u s∈{v | ∃ s∈Icc s₀ s₁,
        P u s=v ∧ v 0+B.shear*v 1∈Icc L R} from ⟨s,hs,rfl,inSlab⟩)
      obtain ⟨z,hz⟩ := member
      refine ⟨z,?_⟩
      change chart.symm (z.val,ps (u,z))=P u s
      rw [scaledPointP,←pointP]
      exact hz
  · intro z
    change ρ⁻¹ • q (0,z)=ρ⁻¹ • q (1,z)
    rw [normalQ,normalQ,qRaw 0 z (rawAt 0 z (Or.inl rfl)),qRaw 1 z (rawAt 1 z (Or.inr rfl))]

  · intro u z hu
    change chart.symm (z.val,qs (u,z))=((L+(R-L)*z.val)/B.front l) • K.curve l
    rw [scaledPointQ,qRaw u z (rawAt u z hu)]

end LateralGraphBox
end
end Trefoil.Cone
