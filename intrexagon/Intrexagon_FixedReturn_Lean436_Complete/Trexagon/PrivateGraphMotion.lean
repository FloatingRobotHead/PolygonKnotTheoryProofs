import TrexagonCompat
import PrivateGraphMetric

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
open OneHole OneHole.Extraction
set_option maxHeartbeats 1800000

theorem FiveArcSeparation.mono {f : Fin 5 → ℝ → Space} {C D : ℝ}
    (h : FiveArcSeparation f C) (cd : C ≤ D) : FiveArcSeparation f D := by
  constructor
  · intro i s hs t ht
    exact (h.selfSep i s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)
  · intro s hs t ht
    exact (h.leftSep s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)
  · intro s hs t ht
    exact (h.rightSep s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)
  · intro i j hi lo hj s hs t ht
    exact (h.crossSep i j hi lo hj s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)
  · intro i hi s hs t ht
    exact (h.earlySep i hi s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)
  · intro i lo hi s hs t ht
    exact (h.lateSep i lo hi s hs t ht).trans (mul_le_mul_of_nonneg_right cd dist_nonneg)

theorem private_graph_motion_of_separation (K : AnalyticKnot) {a l r b : ℝ}
    (al : a<l) (rb : r<b) (ab : K.curve a≠K.curve b)
    {C₀ : ℝ≥0} (C₀1 : 1 ≤ C₀)
    (bounds : FiveArcSeparation (privateGraphArc K ((a,l),(r,b))) C₀)
    {d : ℝ} (hd : d∈Ioo (0:ℝ) 1)
    (away : edge (K.curve a) (K.curve b) d∉closedArc K a l ∪ closedArc K r b) :
    ∃δ>0,∀ᶠp : Marks in 𝓝 ((a,l),(r,b)),
      ∃ (H : Time → Space ≃ₜ Space) (J : Space ≃L[ℝ] Space),
        Continuous (fun z : Time×Space => H z.1 z.2) ∧
        Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧
        (∀x,H 0 x=x) ∧
        H 1 '' closedArc K a l=closedArc K p.1.1 p.1.2 ∧
        H 1 '' closedArc K r b=closedArc K p.2.1 p.2.2 ∧
        (∀q∈Icc (0:ℝ) 1,
          H 1 (edge (K.curve a) (K.curve b) q)=edge (K.curve p.1.1) (K.curve p.2.2) q) ∧
        J (K.curve b-K.curve a)=K.curve p.2.2-K.curve p.1.1 ∧
        (∀x∈ball (edge (K.curve a) (K.curve b) d) δ,
          H 1 x=H 1 (edge (K.curve a) (K.curve b) d)+
            J (x-edge (K.curve a) (K.curve b) d)) := by
  classical
  let z : Marks := ((a,l),(r,b))
  let f := privateGraphArc K z
  let X := edge (K.curve a) (K.curve b) d
  let S := closedArc K a l ∪ closedArc K r b
  have loopCompact (u v : ℝ) : IsCompact (closedArc K u v) :=
    (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
      (isCompact_Icc.image (show Continuous (edge (K.curve v) (K.curve u)) by unfold edge;fun_prop))
  have compactS : IsCompact S := (loopCompact a l).union (loopCompact r b)
  obtain ⟨η,ηp,ballAway⟩ := Metric.mem_nhds_iff.mp
    (compactS.isClosed.isOpen_compl.mem_nhds away)
  let δ := η/2
  have δp : 0<δ := half_pos ηp
  let Q := closedBall X δ
  have compactQ : IsCompact Q := isCompact_closedBall X δ
  have apart : Disjoint S Q := by
    apply Set.disjoint_left.mpr
    intro x hs hq
    exact (ballAway ((closedBall_subset_ball (half_lt_self ηp)) hq)) hs
  obtain ⟨ρ,ρp,gap⟩ := Metric.exists_pos_forall_lt_edist compactS compactQ.isClosed apart
  have positive : 0<(ρ:ℝ) := ρp
  let D : ℝ≥0 := ρ⁻¹
  let C : ℝ≥0 := max C₀ (max D 1)
  have C1 : 1 ≤ C := (le_max_right D 1).trans (le_max_right C₀ (max D 1))
  have C₀C : C₀ ≤ C := le_max_left ..
  have DC : D ≤ C := (le_max_left D 1).trans (le_max_right C₀ (max D 1))
  have boundsC : FiveArcSeparation f C := bounds.mono (by exact_mod_cast C₀C)
  have far : ∀i : Fin 5,i≠4 → ∀u∈Icc (0:ℝ) 1,∀x∈Q,1 ≤ C*dist (f i u) x := by
    intro i hi u hu x hx
    have loops := privateGraphArc_loop_images K (z:=z) al.le rb.le
    have source : f i u∈S := by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
      · left
        rw [←loops.1]
        exact Or.inl ⟨u,hu,rfl⟩
      · left
        rw [←loops.1]
        exact Or.inr ⟨u,hu,rfl⟩
      · right
        rw [←loops.2]
        exact Or.inl ⟨u,hu,rfl⟩
      · right
        rw [←loops.2]
        exact Or.inr ⟨u,hu,rfl⟩
    have lower := gap (f i u) source x hx
    rw [edist_nndist,ENNReal.coe_lt_coe] at lower
    have lowerR : (ρ:ℝ) ≤ dist (f i u) x := (show (ρ:ℝ)<dist (f i u) x from lower).le
    calc
      1=(ρ:ℝ)⁻¹*ρ := (inv_mul_cancel₀ positive.ne').symm
      _ ≤ (D:ℝ)*dist (f i u) x := mul_le_mul_of_nonneg_left lowerR (inv_nonneg.mpr positive.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ C from DC) dist_nonneg
  obtain ⟨k,kp,smallR⟩ := exists_pos_mul_lt (show (0:ℝ)<1 by norm_num)
    ((coordinateExtensionFactor:ℝ)*2*C)
  let ε : ℝ≥0 := ⟨k,kp.le⟩
  have εp : 0<ε := kp
  have small : coordinateExtensionFactor*(2*ε*C)<1 := by
    change (coordinateExtensionFactor:ℝ)*(2*k*C)<1
    nlinarith only [smallR]
  obtain ⟨N,NB⟩ := chord_coordinate ab
  let target (p : Marks) := (K.curve p.1.1,K.curve p.2.2)
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have targetC : Continuous target := (kc.comp continuous_fst.fst).prodMk (kc.comp continuous_snd.snd)
  have nearArc := privateGraphDisplacement_small K z ε εp
  have nearCore := (targetC.continuousAt (x:=z)).eventually
    (affineReturnDisplacement_small N (K.curve a) (K.curve b) compactQ ε εp)
  have costC : Continuous (fun p : Marks =>
      ‖N‖₊*‖((target p).2-K.curve b)-((target p).1-K.curve a)‖₊) := by fun_prop
  have invertible : ∀ᶠp in 𝓝 z,
      ‖N‖₊*‖((target p).2-K.curve b)-((target p).1-K.curve a)‖₊<1 :=
    costC.continuousAt.eventually_lt_const (by simp [target,z])
  have leftNear : ∀ᶠp : Marks in 𝓝 z,p.1.1<p.1.2 :=
    continuous_fst.fst.continuousAt.eventually_lt continuous_fst.snd.continuousAt al
  have rightNear : ∀ᶠp : Marks in 𝓝 z,p.2.1<p.2.2 :=
    continuous_snd.fst.continuousAt.eventually_lt continuous_snd.snd.continuousAt rb
  refine ⟨δ,δp,?_⟩
  filter_upwards [nearArc,nearCore,invertible,leftNear,rightNear] with p arc core inv lp rp
  let displacement := privateGraphDisplacement K z p
  let affine := affineReturnDisplacement N (K.curve a) (K.curve b) (target p)
  have pair : ∀i j s,s∈Icc (0:ℝ) 1 → ∀t,t∈Icc (0:ℝ) 1 →
      dist (displacement i s) (displacement j t) ≤ (2*ε*C)*dist (f i s) (f j t) :=
    five_arc_displacement_bound f displacement boundsC.selfSep boundsC.leftSep boundsC.rightSep
      boundsC.crossSep boundsC.earlySep boundsC.lateSep (fun i => (arc i).1)
      (fun i => (arc i).2) (privateGraphDisplacement_vertices K z p)
  have fitReturn : ∀u∈Icc (0:ℝ) 1,displacement 4 u=affine (f 4 u) := by
    intro u hu
    exact (affineReturnDisplacement_on_chord N (K.curve a) (K.curve b) NB (target p) u).symm
  obtain ⟨H,cf,ci,start,fit,coreFit⟩ := five_arc_motion_with_core f displacement Q affine C1
    pair (fun i => (arc i).2) core.1 (fun x hx => (core.2 x hx).le) fitReturn far small
  obtain ⟨J,germ,direction⟩ := affineReturnDisplacement_linear_germ N (K.curve a) (K.curve b) NB (target p) inv
  have final (i : Fin 5) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : H 1 (f i u)=privateGraphArc K p i u := by
    have h := fit 1 i u hu
    simpa [displacement,privateGraphDisplacement,f] using! h
  have image (i : Fin 5) : H 1 '' (f i '' Icc (0:ℝ) 1)=privateGraphArc K p i '' Icc (0:ℝ) 1 := by
    rw [image_image]
    exact image_congr (fun u hu => final i u hu)
  have sourceImages := privateGraphArc_loop_images K (z:=z) al.le rb.le
  have targetImages := privateGraphArc_loop_images K (z:=p) lp.le rp.le
  refine ⟨H,J,cf,ci,start,?_,?_,?_,direction,?_⟩
  · rw [←sourceImages.1,image_union,image 0,image 1]
    exact targetImages.1
  · rw [←sourceImages.2,image_union,image 2,image 3]
    exact targetImages.2
  · intro q hq
    exact final 4 q hq
  · intro x hx
    have xq : x∈Q := ball_subset_closedBall hx
    have Xq : X∈Q := mem_closedBall_self δp.le
    have oneX := coreFit 1 X Xq
    have onex := coreFit 1 x xq
    simp only [show ((1:Time):ℝ)=(1:ℝ) from rfl,one_smul] at oneX onex
    rw [onex,oneX]
    exact germ x X

end
end Trefoil.GraphMotion
