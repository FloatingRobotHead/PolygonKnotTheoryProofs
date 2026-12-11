import TrexagonCompat
import RegularDevelopableSites
import RegularGeneralFinite
import StationaryWallComparison

namespace Trefoil.Cone
open Set OneHole OneHole.Extraction
noncomputable section

namespace RegularDevelopableGeometry
variable {K : AnalyticKnot} {a t A B C : ℝ}

theorem shortcuts_ambient (D : RegularDevelopableGeometry K a t A B C)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a) :
    ∃ δ>0, ∀ l∈Ioo (t-δ) t, ∀ r∈Ioo t (t+δ),
      AmbientIsotopic (shortcut K a l) (shortcut K a r) := by
  obtain ⟨n,c,x,distinct,sites,cover,hx,kn,⟨G⟩⟩ := D.finite_sites
  exact regular_general_shortcuts_ambient_finite ha ht D.anchor exposed D.terminal
    c x (fun j => curvatureLevel A B C (x j)) distinct sites cover G hx
    (fun j => by simpa only [div_eq_mul_inv,one_div,one_mul] using! kn j)

theorem excludes_localized_loss (D : RegularDevelopableGeometry K a t A B C)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a)
    (i ε : ℝ) (E : Event K) : ¬LocalizedLoss K a t i ε E := by
  obtain ⟨δ,dp,comparison⟩ := D.shortcuts_ambient ha ht exposed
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

end RegularDevelopableGeometry

theorem regular_developable_excludes_loss {K : AnalyticKnot} {a t A B C i : ℝ}
    (D : RegularDevelopableGeometry K a t A B C)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a) :
    ∃ δ>0, ∀ E : Event K, ¬LocalizedLoss K a t i δ E :=
  ⟨1,zero_lt_one,fun E => D.excludes_localized_loss ha ht exposed i 1 E⟩

theorem cylindrical_excludes_loss {K : AnalyticKnot} {a t κ i : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a)
    (anchor : K.curve a=0) (nonzero : κ≠0)
    (terminal : LateralHit K t 1 (1+1/κ))
    (ordinary : ∀ s∈Ioo a t, ∀ x∈Ioo (0:ℝ) 1,
      K.curve s= !₂[x,0,0] → Nonempty (LateralHit K s x (x+1/κ))) :
    ∃ δ>0, ∀ E : Event K, ¬LocalizedLoss K a t i δ E := by
  have level (x : ℝ) : curvatureLevel 1 0 (2*κ) x=x+1/κ := by
    simp only [curvatureLevel,zero_mul,add_zero,mul_one]
    rw [div_mul_eq_div_div,div_self (by norm_num : (2:ℝ)≠0)]
  let D : RegularDevelopableGeometry K a t 1 0 (2*κ) := {
    anchor := anchor
    curvature_nonzero := mul_ne_zero (by norm_num) nonzero
    anchor_nonfocal := one_ne_zero
    terminal_nonfocal := by norm_num
    terminal := by rw [level]; exact terminal
    ordinary := fun s hs x hx eq => by rw [level]; exact ordinary s hs x hx eq
    retained_nonfocal := fun s hs => by simp }
  exact regular_developable_excludes_loss D ha ht exposed

end
end Trefoil.Cone
