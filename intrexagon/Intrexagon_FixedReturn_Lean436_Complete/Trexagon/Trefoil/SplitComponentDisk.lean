import TrexagonCompat
import Trefoil.SplitUnknotDisk
import Trefoil.DisplacedContraction

namespace Trefoil
open Set Metric
open scoped Topology
noncomputable section

private noncomputable def radialPress (a h : ℝ) (x : Space) : Space :=
  ((a+h*(max a ‖x‖-a))/max a ‖x‖) • x

private theorem radialPress_fixed {a h : ℝ} (ap : 0<a) {x : Space} (small : ‖x‖≤a) :
    radialPress a h x=x := by simp [radialPress,max_eq_left small,ap.ne']

private theorem radialPress_norm {a h : ℝ} (ap : 0<a) (hp : 0<h) {x : Space} (large : a≤‖x‖) :
    ‖radialPress a h x‖=a+h*(‖x‖-a) := by
  have xp := ap.trans_le large
  have q := add_pos_of_pos_of_nonneg ap (mul_nonneg hp.le (sub_nonneg.mpr large))
  rw [radialPress,max_eq_right large,norm_smul,Real.norm_of_nonneg (div_nonneg q.le xp.le),div_mul_cancel₀ _ xp.ne']

private theorem radialPress_inv {a h : ℝ} (ap : 0<a) (hp : 0<h) (x : Space) :
    radialPress a h⁻¹ (radialPress a h x)=x := by
  rcases le_total ‖x‖ a with small|large
  · rw [radialPress_fixed ap small,radialPress_fixed ap small]
  have eq := radialPress_norm ap hp large
  have g : a≤‖radialPress a h x‖ := eq ▸ le_add_of_nonneg_right (mul_nonneg hp.le (sub_nonneg.mpr large))
  have nonzero := (ap.trans_le large).ne'
  have den := add_pos_of_pos_of_nonneg ap (mul_nonneg hp.le (sub_nonneg.mpr large))
  rw [radialPress,max_eq_right g,eq,radialPress,max_eq_right large,smul_smul]
  convert! one_smul ℝ x using 2
  field_simp [hp.ne',den.ne',nonzero] <;> ring

private noncomputable def radialCompression {a h : ℝ} (ap : 0<a) (hp : 0<h) : Space ≃ₜ Space where
  toFun := radialPress a h
  invFun := radialPress a h⁻¹
  left_inv := radialPress_inv ap hp
  right_inv := by intro x; simpa using! radialPress_inv ap (inv_pos.mpr hp) x
  continuous_toFun := by unfold radialPress; fun_prop (disch := exact fun x => (ap.trans_le (le_max_left _ ‖x‖)).ne')
  continuous_invFun := by unfold radialPress; fun_prop (disch := exact fun x => (ap.trans_le (le_max_left _ ‖x‖)).ne')

theorem engulf_compact_in_split_ball (H : Space ≃ₜ Space) {r : ℝ} (rp : 0<r)
    {S K : Set Space} (sc : IsCompact S) (kc : IsCompact K) (inside : MapsTo H S (ball 0 r)) :
    ∃ J : Space ≃ₜ Space, EqOn J id S ∧ MapsTo (H ∘ J) K (ball 0 r) := by
  obtain ⟨a,ap,ar,fix⟩ : ∃ a : ℝ, 0<a ∧ a<r ∧ ∀ x∈S, ‖H x‖≤a := by
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨r/2,half_pos rp,half_lt_self rp,by simp⟩
    obtain ⟨x,hx,upper⟩ := sc.exists_isMaxOn ne H.continuous.norm.continuousOn
    have xr := mem_ball_zero_iff.mp (inside hx)
    refine ⟨(r+‖H x‖)/2,by positivity,by linarith,fun y hy => (upper hy).trans (by linarith)⟩
  obtain ⟨m,bound⟩ := (kc.image H.continuous).isBounded.exists_norm_le
  let M := max 1 m
  let h := (r-a)/(2*M)
  have mp : 0<M := zero_lt_one.trans_le (le_max_left ..)
  have hp : 0<h := div_pos (sub_pos.mpr ar) (by positivity)
  have hs : h*M=(r-a)/2 := by dsimp [h]; field_simp [mp.ne'] <;> ring
  let F := radialCompression ap hp
  refine ⟨H.trans (F.trans H.symm),fun x hx => ?_,fun x hx => ?_⟩
  · change H.symm (radialPress a h (H x))=x
    rw [radialPress_fixed ap (fix x hx),H.symm_apply_apply]
  · change H (H.symm (radialPress a h (H x)))∈ball 0 r
    rw [H.apply_symm_apply,mem_ball_zero_iff]
    rcases le_total ‖H x‖ a with lo|hi
    · rw [radialPress_fixed ap lo]; exact lo.trans_lt ar
    · rw [radialPress_norm ap hp hi]
      have b := (bound _ (mem_image_of_mem H hx)).trans (le_max_right 1 m)
      have bd := mul_le_mul_of_nonneg_left (show ‖H x‖-a≤M by linarith) hp.le
      linarith

private theorem equatorialDisk_compact : IsCompact equatorialDisk := by
  have eq : equatorialDisk=closedBall (0:Space) 1 ∩ {x : Space | x 2=0} := by
    ext x; simp only [equatorialDisk,mem_setOf_eq,mem_inter_iff,mem_closedBall_zero_iff,and_comm]
  rw [eq]
  exact (isCompact_closedBall ..).inter_right (isClosed_eq (EuclideanSpace.proj (2:Fin 3)).continuous continuous_const)

theorem split_unknot_spanning_disk {S T : Set Space} (unk : IsUnknot S)
    (sc : IsCompact S) (split : SphereSeparated S T) :
    ∃ F : Space ≃ₜ Space, F '' S=roundCircle ∧ Disjoint (F ⁻¹' equatorialDisk) T := by
  obtain ⟨J,_,_,_,onto⟩ := unk
  obtain ⟨H,r,rp,inside,outside⟩ := split
  let E := J 1
  let K := E ⁻¹' equatorialDisk
  have kc : IsCompact K := E.isCompact_preimage.mpr equatorialDisk_compact
  obtain ⟨M,fix,lands⟩ := engulf_compact_in_split_ball H rp sc kc inside
  refine ⟨M.symm.trans E,?_,disjoint_left.mpr (fun x hx ht => ?_)⟩
  · change (fun x => E (M.symm x)) '' S=roundCircle
    refine (image_congr (g:=E) (fun x hx => congrArg E (M.symm_apply_eq.mpr (fix hx).symm))).trans onto
  · have h := lands (show M.symm x∈K from hx)
    change H (M (M.symm x))∈ball 0 r at h
    rw [M.apply_symm_apply] at h
    exact outside ht (ball_subset_closedBall h)

end
end Trefoil
