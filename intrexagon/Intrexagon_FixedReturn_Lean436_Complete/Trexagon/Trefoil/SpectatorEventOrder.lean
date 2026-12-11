import TrexagonCompat
import Trefoil.SpectatorPlaneOrder

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology

noncomputable section
open private cyclic_volume plane_of_meeting volume_self from Trefoil.SingleOrdinaryCrossing
open private finite_physicalSites from PhysicalEventApproximation

private theorem chord_derivative_continuous (K : AnalyticKnot) (j : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => dslope K.curve p.2 p.1) (j,j) := by
  have d := ((K.analytic j trivial).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)
  have dc := (K.analytic.contDiff (n:=1)).continuous_deriv le_rfl
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have rem := (d.hasStrictFDerivAt.isLittleO.bound (half_pos ep))
  have near := (dc.comp continuous_fst).continuousAt (x:=((j,j) : ℝ × ℝ))
  have diag := near.eventually (ball_mem_nhds (deriv K.curve j) ep)
  filter_upwards [rem,diag] with p e diag
  change dist (dslope K.curve p.2 p.1) (dslope K.curve j j)<ε
  rw [dslope_same]
  by_cases eq : p.1=p.2
  · rw [←eq,dslope_same]; exact diag
  change ‖K.curve p.1-K.curve p.2-(p.1-p.2) • deriv K.curve j‖ ≤ ε/2*‖p.1-p.2‖ at e
  rw [←sub_smul_dslope,←smul_sub,norm_smul,mul_comm] at e
  exact (le_of_mul_le_mul_right e (norm_pos_iff.mpr (sub_ne_zero.mpr eq))).trans_lt (half_lt_self ep)

private theorem volume_continuous_at {α : Type*} [TopologicalSpace α] {x : α}
    (f g h : α → Space) (cf : ContinuousAt f x) (cg : ContinuousAt g x) (ch : ContinuousAt h x) :
    ContinuousAt (fun p => binormalForm (f p) (g p) (h p)) x := by
  have coord (v : α → Space) (hv : ContinuousAt v x) (j : Fin 3) :
      ContinuousAt (fun p => v p j) x := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.continuousAt.comp hv
  change ContinuousAt (fun p => ((f p 1*g p 2-f p 2*g p 1)*h p 0+
    (f p 2*g p 0-f p 0*g p 2)*h p 1)+(f p 0*g p 1-f p 1*g p 0)*h p 2) x
  exact (((((coord f cf 1).mul (coord g cg 2)).sub ((coord f cf 2).mul (coord g cg 1))).mul (coord h ch 0)).add
    ((((coord f cf 2).mul (coord g cg 0)).sub ((coord f cf 0).mul (coord g cg 2))).mul (coord h ch 1))).add
    ((((coord f cf 0).mul (coord g cg 1)).sub ((coord f cf 1).mul (coord g cg 0))).mul (coord h ch 2))

private theorem reverse_volume (D Y X : Space) :
    binormalForm D Y X = -(binormalForm X Y D) := by unfold binormalForm; simp; ring

theorem spectator_side_iff_time_order (K : AnalyticKnot) {a t j z : ℝ}
    (hit : K.curve j=edge (K.curve a) (K.curve t) z)
    (rank : binormalForm (K.curve j-K.curve a) (deriv K.curve j) (deriv K.curve t)≠0) :
    ∃ δ>0, ∀ l∈ball j δ, ∀ r∈ball j δ, l<r → ∀ b∈ball t δ, ∀ q∈ball t δ,
      binormalForm (K.curve l-K.curve a) (K.curve r-K.curve l) (K.curve q-K.curve a)=0 →
      (0<spectatorSideProduct (K.curve a) (K.curve b) (K.curve j) (K.curve l) (K.curve r) ↔
        0<(b-t)*(b-q)) := by
  let A := K.curve a
  let J := K.curve j-A
  let normal (X Y : Space) := binormalForm X Y
  let m (p : (ℝ × ℝ) × (ℝ × ℝ)) := dslope K.curve p.1.2 p.1.1
  let v (p : (ℝ × ℝ) × (ℝ × ℝ)) := dslope K.curve p.2.2 p.2.1
  let w (p : (ℝ × ℝ) × (ℝ × ℝ)) := dslope K.curve t p.2.1
  let ctr := ((j,j),(t,t))
  have cm : ContinuousAt m ctr := (chord_derivative_continuous K j).comp (f:=Prod.fst) (x:=ctr) continuousAt_fst
  have cv : ContinuousAt v ctr := (chord_derivative_continuous K t).comp (f:=Prod.snd) (x:=ctr) continuousAt_snd
  have cw : ContinuousAt w ctr :=
    (continuousAt_dslope_same.mpr (K.analytic t trivial).differentiableAt).comp
      (continuousAt_fst.comp continuousAt_snd)
  have cx : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K.curve p.1.2-A) ctr :=
    (((K.analytic.contDiff (n:=1)).continuous.comp (continuous_snd.comp continuous_fst)).sub continuous_const).continuousAt
  have cj : ContinuousAt (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => J) ctr := continuousAt_const
  have c₀ := volume_continuous_at (fun _ => J) m w cj cm cw
  have c₁ := volume_continuous_at (fun p => K.curve p.1.2-A) m v cx cm cv
  have at0 : 0<(normal J (m ctr) (w ctr))*(normal (K.curve ctr.1.2-A) (m ctr) (v ctr)) := by
    simpa [normal,J,m,w,v,ctr,A] using! mul_self_pos.mpr rank
  obtain ⟨δ,dp,stable⟩ := Metric.mem_nhds_iff.mp (continuousAt_const.eventually_lt (c₀.mul c₁) at0)
  refine ⟨δ,dp,?_⟩
  intro l hl r hr lr b hb q hq coplanar
  let Y := dslope K.curve l r
  let P := K.curve l-A
  let D (s : ℝ) := K.curve s-A
  have near : ((r,l),(b,q))∈ball ctr δ := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,ctr]
    exact ⟨⟨hr,hl⟩,hb,hq⟩
  have good := stable (a:=((r,l),(b,q))) near
  change 0<normal J Y (dslope K.curve t b)*normal P Y (dslope K.curve q b) at good
  let N (X : Space) := binormalForm X (K.curve r-K.curve l)
  have eval (X V : Space) : N X V=(r-l)*normal X Y V := by
    change binormalForm X (K.curve r-K.curve l) V=_
    rw [cyclic_volume X (K.curve r-K.curve l) V,←sub_smul_dslope,map_smul,smul_eq_mul]
    exact congrArg ((r-l)*·) (cyclic_volume X Y V).symm
  have vanished : N J (D t)=0 := by
    have h : J=z • D t := by unfold J D A; rw [hit]; unfold edge; module
    change binormalForm J (K.curve r-K.curve l) (D t)=0
    rw [reverse_volume, h, map_smul, (volume_self ..).1, smul_zero, neg_zero]
  have diff (X : Space) (s : ℝ) (zero : N X (D s)=0) :
      N X (D b)=(b-s)*((r-l)*normal X Y (dslope K.curve s b)) := by
    rw [←eval]
    have shift : D b=D s+(b-s) • dslope K.curve s b := by unfold D; rw [sub_smul_dslope]; abel
    rw [shift,map_add,map_smul,zero,zero_add,smul_eq_mul]
  have p := diff P q coplanar
  have h := diff J t vanished
  change 0<binormalForm (D b) (K.curve r-K.curve l) J * binormalForm (D b) (K.curve r-K.curve l) P ↔ _
  rw [reverse_volume (D b) _ J,reverse_volume (D b) _ P]
  change 0< -(N J (D b)) * -(N P (D b)) ↔ _
  rw [h,p,neg_mul_neg]
  have positive := mul_pos (sq_pos_of_pos (sub_pos.mpr lr)) good
  rw [show ((b-t)*((r-l)*normal J Y (dslope K.curve t b)))*((b-q)*((r-l)*normal P Y (dslope K.curve q b))) =
      ((b-t)*(b-q))*((r-l)^2*(normal J Y (dslope K.curve t b)*normal P Y (dslope K.curve q b))) by ring]
  exact mul_pos_iff_of_pos_right positive

end
end Trefoil.OneHole.Extraction
