import TrexagonCompat
import Trefoil.RegularRailSphere
import Trefoil.FiberShiftBound

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc
open private strand_in_disk from CrossingBands
open private sphere_width_mask from Trefoil.RegularRailSphere

noncomputable def bandUpperCoordinates (k : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1,p.2+fullStrand k p.1)

private theorem railClosure_image (D : (ℝ × ℂ) ≃ₜ Space) (M : Space ≃ₜ Space) (O : Set (ℝ × ℂ)) (k : ℝ) :
    M '' railClosure D O k=railClosure (D.trans M) O k := by
  unfold railClosure
  rw [image_union,image_iUnion,image_image]; congr 1
  apply iUnion_congr; intro e; rw [←range_comp]; rfl

set_option maxHeartbeats 1200000 in

theorem isotopic_crossing_of_transverse_upper_rail (D : (ℝ × ℂ) ≃ₜ Space)
    (O : Set (ℝ × ℂ)) (compact : IsCompact O) {k j r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (core : ∀ z : Time, ‖D (bandUpperCoordinates k (z.val,0))‖=r ↔ z.val=c)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r)
    (outside : ∀ p∈O, (p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) ∧ ‖D p‖≠r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖D (bandUpperCoordinates k p)‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic (railClosure D O k) (railClosure D O j) := by
  obtain ⟨mask,rangeV,one,vanish,bad⟩ := sphere_width_mask D hc ends
  obtain ⟨z,_,largest⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=Time)) (crossingStrand k).continuous.norm.continuousOn
  let η := (1+‖crossingStrand k z‖)/2
  have ηp : 0<η := by dsimp [η]; positivity
  have η1 : η<1 := by dsimp [η]; linarith [strand_in_disk sk z]
  have size (s : ℝ) : ‖fullStrand k s‖≤‖crossingStrand k z‖ := by
    have bound := largest (mem_univ (projIcc 0 1 zero_le_one s))
    exact bound
  let bound : ℝ≥0 := ⟨‖crossingStrand k z‖/η,div_nonneg (norm_nonneg _) ηp.le⟩
  have boundSmall : bound<1 := by
    apply NNReal.coe_lt_coe.mp
    change ‖crossingStrand k z‖/η<1
    apply (div_lt_one ηp).mpr
    dsimp [η]; linarith [strand_in_disk sk z]
  let shift : C(ℝ,ℝ × ℂ) := ⟨fun s => (0,((1-mask s)/η) • fullStrand k s),by fun_prop⟩
  have small (s) : ‖shift s‖≤bound := by
    have nonneg := sub_nonneg.mpr (rangeV s).2
    have factor := div_nonneg nonneg ηp.le
    change max ‖(0:ℝ)‖ ‖((1-mask s)/η) • fullStrand k s‖≤‖crossingStrand k z‖/η
    rw [max_le_iff,norm_smul,Real.norm_of_nonneg factor]; constructor
    · simp only [norm_zero]; positivity
    · apply (mul_le_mul_of_nonneg_left (size s) factor).trans
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ ηp.le
      nlinarith [mul_nonneg (norm_nonneg (crossingStrand k z)) (rangeV s).1]
  let weight (p : ℝ × ℂ) := min η (max 0 (1-‖p.2‖))
  have ls : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) := LipschitzWith.of_dist_le_mul (fun x y => by
    simpa [Prod.dist_eq] using! le_max_right (dist x.1 y.1) (dist x.2 y.2))
  have lip : LipschitzWith 1 weight := by
    simpa only [zero_add,one_mul] using!
      ((((LipschitzWith.const (1:ℝ)).sub (lipschitzWith_one_norm.comp ls)).const_max 0).const_min η)
  obtain ⟨H,_,_,act⟩ := Cap.fiber_shift_motion_of_bound (ContinuousLinearMap.fst ℝ ℝ ℂ) shift (by intro s; rfl) boundSmall small weight lip
  let A := H 1
  let E := A.trans D
  have fixed (p : ℝ × ℂ) (out : p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) : A p=p := by
    rw [show A p=_ from act 1 p]
    rcases out with before|after|far
    · simp [shift,one _ (.inl before)]
    · simp [shift,one _ (.inr after)]
    · simp [weight,max_eq_left (sub_nonpos.mpr far),min_eq_right ηp.le]
  have expr (p : ℝ × ℂ) (close : ‖p.2‖≤1-η) :
      A p=(p.1,p.2+((1-mask p.1):ℝ) • fullStrand k p.1) := by
    have eq : weight p=η := min_eq_left ((show η≤1-‖p.2‖ by linarith).trans (le_max_right ..))
    rw [show A p=_ from act 1 p,eq]
    apply Prod.ext
    · simp [shift]
    · change p.2+((1:ℝ)*η) • (((1-mask p.1)/η) • fullStrand k p.1)=_
      rw [one_mul,smul_smul,show η*((1-mask p.1)/η)=(1-mask p.1) by field_simp]
  have center {p : ℝ × ℂ} (z : mask p.1=0) (small : ‖p.2‖≤1-η) :
      A p=bandUpperCoordinates k p := by rw [expr p small,z]; simp [bandUpperCoordinates,Complex.real_smul]
  have axis (t : Time) : ‖E (t.val,0)‖=r ↔ t.val=c := by
    have small0 : ‖(0:ℂ)‖≤1-η := by simp [η1.le]
    let u : Time := ⟨(1-mask t.val),by linarith [(rangeV t.val).2],by linarith [(rangeV t.val).1]⟩
    have formula : A (t.val,0)=chordBand k (t,u) := by
      calc
        A (t.val,0) = (t.val, (0:ℂ)+((1-mask t.val):ℝ) • fullStrand k t.val) :=
          expr (t.val,0) small0
        _ = chordBand k (t,u) := by
          simp only [zero_add,Complex.real_smul,chordBand,fullStrand,ContinuousMap.comp_apply,ContinuousMap.coe_mk,projIcc_val,u]
    change ‖D (A (t.val,0))‖=r ↔ _
    constructor
    · intro hit
      have zero := bad t u (by rwa [←formula])
      exact (core t).mp (by rwa [←center (p:=(t.val,0)) zero small0])
    · intro eq
      rw [center (p:=(t.val,0)) (show mask t.val=0 from eq ▸ vanish.self_of_nhds) small0]; exact (core t).mpr eq
  have localEq : ∀ᶠ p : ℝ × ℂ in 𝓝 (c,0), E p=D (bandUpperCoordinates k p) := by
    have nb : ∀ᶠ p : ℝ × ℂ in 𝓝 (c,0), ‖p.2‖<1-η :=
      continuous_snd.norm.continuousAt.eventually_lt_const (by simpa using! sub_pos.mpr η1)
    filter_upwards [continuous_fst.continuousAt (x:=(c,(0:ℂ))) vanish,nb] with p zero near
    exact congrArg D (center zero near.le)
  have prop := isotopic_crossing_of_transverse_rail E O compact nk sk sj lo hi rp hc axis
    (fun z hz u => by
      change ‖D (A (chordBand k (z,u)))‖≠r
      rw [fixed _ (by rcases hz with rfl|rfl; exacts [.inl le_rfl,.inr (.inl le_rfl)])]
      exact ends z hz u)
    (fun p hp => ⟨(outside p hp).1,by change ‖D (A p)‖≠r; rw [fixed _ (outside p hp).1]; exact (outside p hp).2⟩)
    (der.congr_of_eventuallyEq (localEq.mono (fun _ eq => congrArg norm eq.symm))) trans
  let M := E.symm.trans D
  have reduce (v : ℝ) : M '' railClosure E O v=railClosure D O v := by
    rw [railClosure_image]
    have eq : E.trans M=D := Homeomorph.ext (fun x => by simp [M])
    rw [eq]
  rw [←reduce k,←reduce j]
  exact OneHole.Extraction.CurvedModel.ambient_image M prop

end
end Trefoil.Tangle
