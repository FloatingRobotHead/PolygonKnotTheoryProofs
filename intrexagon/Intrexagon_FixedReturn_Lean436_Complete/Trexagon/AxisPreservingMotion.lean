import TrexagonCompat
import AsymmetricCapGap

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal
noncomputable section

noncomputable def clippedCoordinate (p : Space →L[ℝ] ℝ) (X x : Space) : ℝ :=
  max (-1) (min 1 (p (x-X)))

theorem clippedCoordinate_lipschitz (p : Space →L[ℝ] ℝ) (X : Space) :
    LipschitzWith ‖p‖₊ (clippedCoordinate p X) := by
  have shift : LipschitzWith 1 (fun x : Space => x-X) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
  simpa only [clippedCoordinate, mul_one, max_comm,min_comm,Function.comp_apply] using!
    ((p.lipschitz.comp shift).min_const 1).max_const (-1)

theorem clippedCoordinate_abs_le (p : Space →L[ℝ] ℝ) (X x : Space) :
    |clippedCoordinate p X x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem clippedCoordinate_eq (p : Space →L[ℝ] ℝ) (X x : Space)
    (h : |p (x-X)|≤1) : clippedCoordinate p X x=p (x-X) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  simp only [clippedCoordinate,min_eq_right hi,max_eq_right lo]

theorem compact_closed_lipschitz_cutoff {K R : Set Space}
    (compact : IsCompact K) (closed : IsClosed R) (clear : Disjoint K R) :
    ∃ w : Space → ℝ, ∃ L : ℝ≥0,
      LipschitzWith L w ∧ (∀x,0≤w x ∧ w x≤1) ∧
      (∀x∈K,w x=1) ∧ (∀x∈R,w x=0) := by
  classical
  obtain ⟨d,dp,gap⟩ := Metric.exists_pos_forall_lt_edist compact closed clear
  let δ : ℝ := d
  have pos : 0<δ := dp
  let v (x : Space) := if R.Nonempty then min δ (infDist x R) else δ
  have lip : LipschitzWith 1 v := by
    by_cases h : R.Nonempty
    · simpa [v,h,min_comm] using! (lipschitz_infDist_pt R).min_const δ
    · simpa [v,h] using! (LipschitzWith.const' (K:=1) δ : LipschitzWith 1 (fun _ : Space => δ))
  let w (x : Space) := δ⁻¹*v x
  have wl : LipschitzWith (‖δ⁻¹‖₊*1) w :=
    (lipschitzWith_smul (δ⁻¹)).comp lip
  refine ⟨w,_,wl,?_,?_,?_⟩
  · intro x
    have v0 : 0≤v x := by
      dsimp [v]
      split_ifs
      · exact le_min pos.le infDist_nonneg
      · exact pos.le
    have v1 : v x≤δ := by
      dsimp [v]
      split_ifs
      · exact min_le_left ..
      · exact le_rfl
    constructor
    · exact mul_nonneg (inv_nonneg.mpr pos.le) v0
    · calc
        w x ≤ δ⁻¹*δ := mul_le_mul_of_nonneg_left v1 (inv_nonneg.mpr pos.le)
        _ = 1 := inv_mul_cancel₀ pos.ne'
  · intro x hx
    have eq : v x=δ := by
      dsimp [v]
      split_ifs with h
      · apply min_eq_left
        apply (le_infDist h).mpr
        intro y hy
        have e := gap x hx y hy
        rw [edist_nndist,ENNReal.coe_lt_coe] at e
        exact (show (d:ℝ)<dist x y from e).le
      · rfl
    simp [w,eq,pos.ne']
  · intro x hx
    simp [w,v,show R.Nonempty from ⟨x,hx⟩,infDist_zero_of_mem hx,pos.le]

theorem cutoff_clipped_coordinate_lipschitz
    {w : Space → ℝ} {L : ℝ≥0} (wl : LipschitzWith L w)
    (wb : ∀x,0≤w x ∧ w x≤1) (p : Space →L[ℝ] ℝ) (X : Space) :
    LipschitzWith (‖p‖₊+L) (fun x => w x*clippedCoordinate p X x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let f := clippedCoordinate p X
  have eq : w x*f x-w y*f y=w x*(f x-f y)+(w x-w y)*f y := by ring
  have est := abs_add_le (w x*(f x-f y)) ((w x-w y)*f y)
  rw [←eq,abs_mul,abs_mul,abs_of_nonneg (wb x).1] at est
  have first := mul_le_mul (wb x).2
    ((clippedCoordinate_lipschitz p X).dist_le_mul x y)
    (dist_nonneg (x:=f x) (y:=f y)) zero_le_one
  have second := mul_le_mul (wl.dist_le_mul x y)
    (clippedCoordinate_abs_le p X y) (abs_nonneg (f y))
    (mul_nonneg L.property (dist_nonneg (x:=x) (y:=y)))
  simp only [one_mul,Real.dist_eq,NNReal.coe_add,coe_nnnorm,mul_one] at first second ⊢
  change |w x*f x-w y*f y|≤(‖p‖+(L:ℝ))*dist x y
  linarith

theorem localized_diagonal_step
    (X U V : Space) (p q : Space →L[ℝ] ℝ)
    (pu : p U=1) (pv : p V=0) (qu : q U=0) (qv : q V=1)
    {K R : Set Space} {w : Space → ℝ} {L : ℝ≥0}
    (wl : LipschitzWith L w) (wb : ∀x,0≤w x ∧ w x≤1)
    (wk : ∀x∈K,w x=1) (wr : ∀x∈R,w x=0)
    {a b : ℝ}
    (small : ‖a‖₊*‖U‖₊*(‖p‖₊+L)+‖b‖₊*‖V‖₊*(‖q‖₊+L)<1) :
    ∃ H : Space ≃ₜ Space,
      (∀x∈R,H x=x) ∧
      (∀m n : ℝ, |m|≤1 → |n|≤1 → X+m • U+n • V∈K →
        H (X+m • U+n • V)=X+((1+a)*m) • U+((1+b)*n) • V) ∧
      (∀r : ℝ, ∃s : ℝ,H (X+r • U)=X+s • U) ∧
      (∀r : ℝ, ∃s : ℝ,H (X+r • V)=X+s • V) := by
  let F (x : Space) := (w x*clippedCoordinate p X x) • U
  let G (x : Space) := (w x*clippedCoordinate q X x) • V
  have fL : LipschitzWith (‖U‖₊*(‖p‖₊+L)) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (cutoff_clipped_coordinate_lipschitz wl wb p X).dist_le_mul x y
    simpa only [F,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,NNReal.coe_mul,
      coe_nnnorm,NNReal.coe_add,Real.dist_eq,mul_comm,mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_right h (norm_nonneg U)
  have gL : LipschitzWith (‖V‖₊*(‖q‖₊+L)) G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (cutoff_clipped_coordinate_lipschitz wl wb q X).dist_le_mul x y
    simpa only [G,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,NNReal.coe_mul,
      coe_nnnorm,NNReal.coe_add,Real.dist_eq,mul_comm,mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_right h (norm_nonneg V)
  let D (x : Space) := a • F x+b • G x
  have dL : LipschitzWith
      (‖a‖₊*‖U‖₊*(‖p‖₊+L)+‖b‖₊*‖V‖₊*(‖q‖₊+L)) D := by
    simpa [D,mul_assoc] using!
      ((lipschitzWith_smul a).comp fL).add ((lipschitzWith_smul b).comp gL)
  obtain ⟨H,_,_,form⟩ := small_displacement_motion small dL
  have formula (x : Space) : H 1 x=x+D x := by simpa using! form 1 x
  refine ⟨H 1,?_,?_,?_,?_⟩
  · intro x hx
    simp [formula,D,F,G,wr x hx]
  · intro m n hm hn hk
    have cp : p (X+m • U+n • V-X)=m := by simp [map_add,map_sub,pu,pv]
    have cq : q (X+m • U+n • V-X)=n := by simp [map_add,map_sub,qu,qv]
    have ep := clippedCoordinate_eq p X (X+m • U+n • V) (by rw [cp]; exact hm)
    have eq := clippedCoordinate_eq q X (X+m • U+n • V) (by rw [cq]; exact hn)
    rw [cp] at ep
    rw [cq] at eq
    simp only [formula,D,F,G,wk _ hk,one_mul,ep,eq]
    module
  · intro r
    have cq : clippedCoordinate q X (X+r • U)=0 := by simp [clippedCoordinate,qu]
    refine ⟨r+a*(w (X+r • U)*clippedCoordinate p X (X+r • U)),?_⟩
    simp only [formula,D,F,G,cq,mul_zero,zero_smul,smul_zero,add_zero]
    module
  · intro r
    have cp : clippedCoordinate p X (X+r • V)=0 := by simp [clippedCoordinate,pv]
    refine ⟨r+b*(w (X+r • V)*clippedCoordinate q X (X+r • V)),?_⟩
    simp only [formula,D,F,G,cp,mul_zero,zero_smul,smul_zero,zero_add]
    module

theorem homeomorph_axis_interval_image (H : Space ≃ₜ Space)
    (X U : Space) (p : Space →L[ℝ] ℝ) (pu : p U=1)
    (atZero : H X=X) (atOne : H (X+U)=X+U)
    (line : ∀r : ℝ,∃s : ℝ,H (X+r • U)=X+s • U)
    {s t : ℝ} (order : s≤t) :
    H '' ((fun r : ℝ => X+r • U) '' Icc s t)=
      (fun r : ℝ => X+r • U) ''
        Icc (p (H (X+s • U)-X)) (p (H (X+t • U)-X)) := by
  let f (r : ℝ) := p (H (X+r • U)-X)
  have rep (r : ℝ) : H (X+r • U)=X+f r • U := by
    obtain ⟨v,hv⟩ := line r
    have fv : f r=v := by simp [f,hv,pu]
    rw [fv]
    exact hv
  have fc : Continuous f := by
    dsimp [f]
    fun_prop
  have fi : Function.Injective f := by
    intro a b eq
    have hi : H (X+a • U)=H (X+b • U) := by rw [rep,rep,eq]
    have hp := congrArg (fun z : Space => p (z-X)) (H.injective hi)
    simpa [pu] using! hp
  have fz : f 0=0 := by simp [f,atZero]
  have fo : f 1=1 := by simp [f,atOne,pu]
  have mono : StrictMono f := by
    rcases fc.strictMono_of_inj fi with hm|ha
    · exact hm
    · have h := ha (show (0:ℝ)<1 by norm_num)
      rw [fz,fo] at h
      norm_num at h
  ext z
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨f r,⟨mono.monotone hr.1,mono.monotone hr.2⟩,(rep r).symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc order fc.continuousOn hv
    exact ⟨X+r • U,⟨r,hr,rfl⟩,(rep r).trans (by rw [eq])⟩

theorem corner_coordinate_projections (X A B velocity : Space)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X]) :
    ∃p q : Space →L[ℝ] ℝ,
      p (A-X)=1 ∧ p (B-X)=0 ∧ q (A-X)=0 ∧ q (B-X)=1 := by
  let v : Fin 3 → Space := ![velocity,A-X,B-X]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (j : Fin 3) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (basis.coord j)
  have coord (i j : Fin 3) : N j (v i)=if i=j then 1 else 0 := by
    rw [←bv]
    simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  refine ⟨N 1,N 2,?_,?_,?_,?_⟩
  · exact coord 1 1
  · exact coord 2 1
  · exact coord 1 2
  · exact coord 2 2

end
end Trefoil.Tangle
