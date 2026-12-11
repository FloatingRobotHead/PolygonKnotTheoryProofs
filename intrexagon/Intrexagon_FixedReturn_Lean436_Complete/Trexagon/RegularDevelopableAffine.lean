import TrexagonCompat
import RegularDevelopableLoss
import RegularAffineExposed

namespace Trefoil
open Set OneHole OneHole.Extraction
noncomputable section

noncomputable def affineFrameHomeomorph (F : Space ≃ᵃ[ℝ] Space) : Space ≃ₜ Space where
  toEquiv := F.toEquiv
  continuous_toFun := by
    convert! F.linear.toContinuousLinearEquiv.continuous.add (continuous_const (y:=F 0)) using 1
    funext x
    exact affine_formula F x
  continuous_invFun := by
    convert! F.symm.linear.toContinuousLinearEquiv.continuous.add
      (continuous_const (y:=F.symm 0)) using 1
    funext x
    exact affine_formula F.symm x

theorem edge_affine_frame (F : Space ≃ᵃ[ℝ] Space) (A B : Space) (u : ℝ) :
    edge (F A) (F B) u=F (edge A B u) := by
  rw [affine_formula F A,affine_formula F B,affine_formula F (edge A B u)]
  simp only [edge,map_add,map_smul]
  module

theorem shortcut_affine_frame (K : AnalyticKnot) (F : Space ≃ᵃ[ℝ] Space) (a t : ℝ) :
    shortcut (affineKnot K F) a t=F '' shortcut K a t := by
  rw [shortcut,shortcut,image_union,image_image,image_image]
  congr 1
  apply image_congr
  intro u hu
  exact edge_affine_frame F (K.curve t) (K.curve a) u

namespace Cone.RegularDevelopableGeometry

theorem shortcuts_ambient_original {K : AnalyticKnot} {a t A B C : ℝ}
    (F : Space ≃ᵃ[ℝ] Space)
    (D : RegularDevelopableGeometry (affineKnot K F) a t A B C)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a) :
    ∃ δ>0, ∀ l∈Ioo (t-δ) t, ∀ r∈Ioo t (t+δ),
      AmbientIsotopic (shortcut K a l) (shortcut K a r) := by
  obtain ⟨δ,dp,compare⟩ := D.shortcuts_ambient ha ht (exposed.affine F)
  refine ⟨δ,dp,?_⟩
  intro l hl r hr
  have h := (compare l hl r hr).conjugate (affineFrameHomeomorph F).symm
  rw [shortcut_affine_frame,shortcut_affine_frame,image_image,image_image] at h
  change AmbientIsotopic ((fun x => F.symm (F x)) '' shortcut K a l)
    ((fun x => F.symm (F x)) '' shortcut K a r) at h
  simpa only [F.symm_apply_apply,image_id'] using! h

theorem excludes_localized_loss_original {K : AnalyticKnot} {a t A B C : ℝ}
    (F : Space ≃ᵃ[ℝ] Space)
    (D : RegularDevelopableGeometry (affineKnot K F) a t A B C)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a)
    (i ε : ℝ) (E : Event K) : ¬LocalizedLoss K a t i ε E := by
  obtain ⟨δ,dp,comparison⟩ := D.shortcuts_ambient_original F ha ht exposed
  apply StationaryWall.excludes_of_arbitrarily_close_comparisons (i:=i) ?_ ε E
  intro η ep
  let μ := min δ η/2
  have mp : 0<μ := half_pos (lt_min dp ep)
  have md : μ<δ := (half_lt_self (lt_min dp ep)).trans_le (min_le_left ..)
  have me : μ<η := (half_lt_self (lt_min dp ep)).trans_le (min_le_right ..)
  have motion := comparison (t-μ) ⟨by linarith,by linarith⟩
    (t+μ) ⟨by linarith,by linarith⟩
  exact ⟨t-μ,⟨by linarith,by linarith⟩,t+μ,⟨by linarith,by linarith⟩,
    fun h => motion.symm.trans h,fun h => motion.trans h⟩

end Cone.RegularDevelopableGeometry

theorem Cone.regular_developable_excludes_loss_original
    {K : AnalyticKnot} {a t A B C i : ℝ} (F : Space ≃ᵃ[ℝ] Space)
    (D : RegularDevelopableGeometry (affineKnot K F) a t A B C)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a) :
    ∃ δ>0, ∀ E : Event K, ¬LocalizedLoss K a t i δ E :=
  ⟨1,zero_lt_one,fun E => D.excludes_localized_loss_original F ha ht exposed i 1 E⟩

end
end Trefoil
