import TrexagonCompat
import RegularConeSites
import RegularConeFinite
import StationaryWallComparison

namespace Trefoil.Cone
open Set OneHole OneHole.Extraction
noncomputable section

namespace RegularConeGeometry
variable {K : AnalyticKnot} {a t p : ℝ}

theorem shortcuts_ambient (D : RegularConeGeometry K a t p)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a) :
    ∃ δ>0, ∀ l∈Ioo (t-δ) t, ∀ r∈Ioo t (t+δ),
      AmbientIsotopic (shortcut K a l) (shortcut K a r) := by
  obtain ⟨n,c,x,distinct,sites,cover,hx,px,⟨G⟩⟩ := D.finite_sites
  exact regular_cone_shortcuts_ambient_finite ha ht D.anchor exposed D.terminal
    D.anchor_nonfocal D.terminal_nonfocal c x distinct sites cover G hx px

theorem excludes_localized_loss (D : RegularConeGeometry K a t p)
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

end RegularConeGeometry

theorem regular_cone_excludes_loss {K : AnalyticKnot} {a t p i : ℝ}
    (D : RegularConeGeometry K a t p)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a) :
    ∃ δ>0, ∀ E : Event K, ¬LocalizedLoss K a t i δ E :=
  ⟨1,zero_lt_one,fun E => D.excludes_localized_loss ha ht exposed i 1 E⟩

end
end Trefoil.Cone
