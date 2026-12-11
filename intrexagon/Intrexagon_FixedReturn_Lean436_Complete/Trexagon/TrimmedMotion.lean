import TrexagonCompat
import NearbyQuad
import Trefoil.Ambient
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Trefoil.TrimmedMotion
open Set Metric Filter
open scoped Topology
open scoped NNReal Topology
noncomputable section

theorem endpoint_weight (A S B F : Space) (Q : Set Space) (closedQ : IsClosed Q)
    (hasQ : Q.Nonempty) (AS : S≠A)
    (radial : ∀ x∈Q, dist S A≤dist x A)
    (clear : Disjoint (edge A B '' Icc 0 1) Q)
    (L : Space → ℝ) {c : ℝ≥0} (lip : LipschitzWith c L)
    (fitS : ∀ t∈Icc (0:ℝ) 1,L (edge A S t)=1-t)
    (fitB : ∀ t∈Icc (0:ℝ) 1,L (edge A B t)=1-t)
    (fitF : ∀ t∈Icc (0:ℝ) 1,L (edge B F t)=0) :
    ∃ (k : ℝ≥0) (w : Space → ℝ), LipschitzWith k w ∧
      (∀ x∈Q,w x=0) ∧ (∀ t∈Icc (0:ℝ) 1,w (edge A S t)=1-t) ∧
      (∀ t∈Icc (0:ℝ) 1,w (edge A B t)=1-t) ∧ (∀ t∈Icc (0:ℝ) 1,w (edge B F t)=0) := by
  let seg := edge A B '' Icc 0 1
  have compact : IsCompact seg := isCompact_Icc.image (by unfold edge; fun_prop)
  have has : seg.Nonempty := ⟨_,⟨0,by norm_num,rfl⟩⟩
  obtain ⟨m,hm,lower⟩ := compact.exists_isMinOn has (continuous_infDist_pt Q).continuousOn
  let δ := infDist m Q
  have dp : 0<δ := (closedQ.notMem_iff_infDist_pos hasQ).mp (Set.disjoint_left.mp clear hm)
  have rp : 0<dist S A := dist_pos.mpr AS
  let scale (q : ℝ) : ℝ →L[ℝ] ℝ := q • ContinuousLinearMap.id ℝ ℝ
  have scale_apply (q z : ℝ) : scale q z=q*z := rfl
  let rad (x : Space) := 1-scale (dist S A)⁻¹ (dist x A)
  let floor (x : Space) := scale δ⁻¹ (infDist x Q)
  have lr := (LipschitzWith.const (1:ℝ)).sub ((scale (dist S A)⁻¹).lipschitz.comp (LipschitzWith.dist_left A))
  have lf := (scale δ⁻¹).lipschitz.comp (lipschitz_infDist_pt Q)
  let w (x : Space) := min (max (L x) 0) (max (rad x) (floor x))
  have wf (x) : 0≤floor x := mul_nonneg (inv_nonneg.mpr dp.le) infDist_nonneg
  refine ⟨_,w,(lip.max_const 0).min (lr.max lf),?_,?_,?_,?_⟩
  · intro x hx
    have r : rad x≤0 := by
      change 1-(dist S A)⁻¹*dist x A≤0
      have := mul_le_mul_of_nonneg_left (radial x hx) (inv_nonneg.mpr rp.le)
      rw [inv_mul_cancel₀ rp.ne'] at this; linarith
    simp [w,floor,scale_apply,infDist_zero_of_mem hx,max_eq_right r]
  · intro t ht
    have norm : dist (edge A S t) A=t*dist S A := by
      rw [dist_eq_norm,show edge A S t-A=t • (S-A) by unfold edge; module,
        norm_smul,Real.norm_of_nonneg ht.1,dist_eq_norm]
    have r : rad (edge A S t)=1-t := by dsimp [rad]; rw [scale_apply,norm]; field_simp
    dsimp only [w]
    rw [fitS t ht,max_eq_left (sub_nonneg.mpr ht.2),r,min_eq_left (le_max_left ..)]
  · intro t ht
    have le : δ ≤ infDist (edge A B t) Q := lower (mem_image_of_mem _ ht)
    have fl : 1≤floor (edge A B t) := by
      have h := mul_le_mul_of_nonneg_left le (inv_nonneg.mpr dp.le)
      rwa [inv_mul_cancel₀ dp.ne'] at h
    dsimp only [w]
    rw [fitB t ht,max_eq_left (sub_nonneg.mpr ht.2),min_eq_left]
    exact (sub_le_self 1 ht.1).trans (fl.trans (le_max_right ..))
  · intro t ht; simp [w,fitF t ht,(wf _).trans (le_max_right (rad _) _)]

theorem affine_four (A S B F : Space) (ind : LinearIndependent ℝ ![A-B,S-B,F-B])
    (a s b f : ℝ) :
    ∃ (k : ℝ≥0) (L : Space → ℝ), LipschitzWith k L ∧ L A=a ∧ L S=s ∧ L B=b ∧ L F=f ∧
      ∀ X Y t,L (edge X Y t)=(1-t)*L X+t*L Y := by
  let M := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (M : Fin 3 → Space)=![A-B,S-B,F-B] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N := LinearMap.toContinuousLinearMap (M.constr ℝ (![a-b,s-b,f-b] : Fin 3 → ℝ))
  let L (x : Space) := N (x-B)+b
  have col (i : Fin 3) : N ((![A-B,S-B,F-B] : Fin 3 → Space) i)=(![a-b,s-b,f-b] : Fin 3 → ℝ) i := by
    rw [←bv]; exact M.constr_basis _ _ _
  have ls := LipschitzWith.id.sub (LipschitzWith.const B)
  refine ⟨_,L,(N.lipschitz.comp ls).add (LipschitzWith.const b),?_,?_,by simp [L],?_,?_⟩
  · exact ((congrArg (·+b) (col 0)).trans (sub_add_cancel _ _))
  · exact ((congrArg (·+b) (col 1)).trans (sub_add_cancel _ _))
  · exact ((congrArg (·+b) (col 2)).trans (sub_add_cancel _ _))
  · intro X Y t
    simp only [L,show edge X Y t-B=(1-t) • (X-B)+t • (Y-B) by unfold edge; module,map_add,map_smul,smul_eq_mul]
    ring
private theorem reverse_edge (X Y : Space) (t : ℝ) : edge Y X (1-t)=edge X Y t := by unfold edge; module

theorem move_both_trimmed_ends_bounded (A S B F : Space) (Q : Set Space) (closedQ : IsClosed Q)
    (hasQ : Q.Nonempty) (ind : LinearIndependent ℝ ![A-B,S-B,F-B]) (AS : S≠A) (BF : F≠B)
    (awayA : ∀ x∈Q, dist S A≤dist x A) (awayB : ∀ x∈Q, dist F B≤dist x B)
    (clear : Disjoint (edge A B '' Icc 0 1) Q) :
    ∀ᶠ p : Space × Space in 𝓝 (A,B), ∃ H : Space ≃ₜ Space,
      (∀ x, dist (H x) x ≤ dist p.1 A+dist p.2 B) ∧ (∀ x∈Q,H x=x) ∧
      ∀ t∈Icc (0:ℝ) 1,
        H (edge A S t)=edge p.1 S t ∧ H (edge A B t)=edge p.1 p.2 t ∧
          H (edge B F t)=edge p.2 F t := by
  obtain ⟨_,l,ll,la,ls,lb,lf,led⟩ := affine_four A S B F ind 1 0 0 0
  obtain ⟨_,r,lr,ra,rs,rb,rf,red⟩ := affine_four A S B F ind 0 0 1 0
  obtain ⟨k,w,wl,wq,ws,wb,wf⟩ := endpoint_weight A S B F Q closedQ hasQ AS awayA clear l ll
    (by intros; simp [led,la,ls]) (by intros; simp [led,la,lb]) (by intros; simp [led,lb,lf])
  have reverse : edge B A '' Icc 0 1 ⊆ edge A B '' Icc 0 1 := by
    rintro _ ⟨u,hu,rfl⟩; exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,reverse_edge _ _ _⟩
  obtain ⟨k',w',wl',wq',ws',wb',wf'⟩ := endpoint_weight B F A S Q closedQ hasQ BF awayB (clear.mono_left reverse) r lr
    (by intros; simp [red,rb,rf]) (by intros; simp [red,rb,ra]) (by intros; simp [red,ra,rs])
  let cost (p : Space × Space) := k*‖p.1-A‖₊ + k'*‖p.2-B‖₊
  have cc : Continuous cost := by dsimp [cost]; fun_prop
  have small : ∀ᶠ p in 𝓝 (A,B), cost p<1 := (cc.continuousAt (x:=(A,B))) (Iio_mem_nhds (by simp [cost]))
  filter_upwards [small] with p hp
  let d (x : Space) := min 1 (max 0 (w x)) • (p.1-A)+min 1 (max 0 (w' x)) • (p.2-B)
  have mult (g : Space → ℝ) (j : ℝ≥0) (lg : LipschitzWith j g) (D : Space) :
      LipschitzWith (j*‖D‖₊) (fun x => g x • D) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,←sub_smul,norm_smul]
    have le := mul_le_mul_of_nonneg_right (lg.dist_le_mul x y) (norm_nonneg D)
    simpa only [NNReal.coe_mul,coe_nnnorm,Real.dist_eq,Real.norm_eq_abs,mul_right_comm] using! le
  have lip : LipschitzWith (cost p) d := (mult _ k ((wl.const_max 0).const_min 1) _).add (mult _ k' ((wl'.const_max 0).const_min 1) _)
  obtain ⟨H,_,_,eq⟩ := small_displacement_motion hp lip
  have endmap (x) : H 1 x=x+d x := by simp [eq]
  have bound (z : ℝ) (V : Space) : ‖min 1 (max 0 z) • V‖ ≤ ‖V‖ := by
    rw [norm_smul,Real.norm_of_nonneg (le_min zero_le_one (le_max_left ..))]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)
  refine ⟨H 1,fun x => by
    rw [endmap,dist_eq_norm,add_sub_cancel_left]
    exact (norm_add_le ..).trans (add_le_add (bound ..) (bound ..)),fun x hx => by simp [endmap,d,wq x hx,wq' x hx],?_⟩
  intro t ht
  have flip := wb' (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [reverse_edge A B t,sub_sub_cancel] at flip
  simp only [endmap,d,ws t ht,wf' t ht,wb t ht,flip,wf t ht,ws' t ht,zero_smul,zero_add,add_zero]
  simp [max_eq_right (sub_nonneg.mpr ht.2),min_eq_right (sub_le_self 1 ht.1),max_eq_right ht.1,min_eq_right ht.2]
  simp only [edge]
  constructor
  · module
  constructor <;> module

theorem move_both_trimmed_ends (A S B F : Space) (Q : Set Space) (closedQ : IsClosed Q)
    (hasQ : Q.Nonempty) (ind : LinearIndependent ℝ ![A-B,S-B,F-B]) (AS : S≠A) (BF : F≠B)
    (awayA : ∀ x∈Q, dist S A≤dist x A) (awayB : ∀ x∈Q, dist F B≤dist x B)
    (clear : Disjoint (edge A B '' Icc 0 1) Q) :
    ∀ᶠ p : Space × Space in 𝓝 (A,B), ∃ H : Space ≃ₜ Space, (∀ x∈Q,H x=x) ∧
      ∀ t∈Icc (0:ℝ) 1,
        H (edge A S t)=edge p.1 S t ∧ H (edge A B t)=edge p.1 p.2 t ∧
          H (edge B F t)=edge p.2 F t := by
  filter_upwards [move_both_trimmed_ends_bounded A S B F Q closedQ hasQ ind AS BF awayA awayB clear]
    with p result
  obtain ⟨H,_,fixed,edges⟩ := result
  exact ⟨H,fixed,edges⟩

end
end Trefoil.TrimmedMotion
