import TrexagonCompat
import Trefoil.RadialSeparatingSphere
import RailIntervalCrossing

namespace Trefoil.Tangle.BandTrim
open Set Metric Topology
open private separating_radius rayDirection positive_ray_direction continuous_radial_scale
  from Trefoil.RadialSeparatingSphere
noncomputable section

private theorem radial_union_eq (I J : Set Space) : radial (I ∪ J) = radial I ∪ radial J := by
  ext y
  constructor
  · rintro ⟨⟨t,x⟩,⟨ht,hx|hx⟩,eq⟩
    exacts [Or.inl ⟨(t,x),⟨ht,hx⟩,eq⟩, Or.inr ⟨(t,x),⟨ht,hx⟩,eq⟩]
  · rintro (⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩ | ⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩)
    exacts [⟨(t,x),⟨ht,Or.inl hx⟩,eq⟩,⟨(t,x),⟨ht,Or.inr hx⟩,eq⟩]

private theorem norm_le_of_radial {S : Set Space} {y : Space} (hy : y ∈ radial S) :
    ∃ x ∈ S, ‖y‖ ≤ ‖x‖ := by
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := hy
  refine ⟨x,hx,?_⟩
  change ‖t • x‖ ≤ ‖x‖
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem separator_preserving_marked_levels {I O M : Set Space} {r : ℝ}
    (ci : IsCompact I) (co : IsCompact O) (cm : IsCompact M) (origin : 0 ∈ I) (rp : 0 < r)
    (io : Disjoint (radial I) O)
    (im : Disjoint (radial I) (M ∩ {x | r ≤ ‖x‖}))
    (mo : Disjoint (radial (M ∩ {x | ‖x‖ ≤ r})) O) :
    ∃ H : Space ≃ₜ Space, MapsTo H I (ball 0 1) ∧ MapsTo H O (closedBall 0 1)ᶜ ∧
      (∀ x (s : ℝ), 0 ≤ s → H (s • x) = s • H x) ∧
      ∀ x ∈ M, (‖H x‖ < 1 ↔ ‖x‖ < r) ∧ (‖H x‖ = 1 ↔ ‖x‖ = r) ∧
        (1 < ‖H x‖ ↔ r < ‖x‖) := by
  let A := M ∩ {x : Space | ‖x‖ ≤ r}
  let B := M ∩ {x : Space | r ≤ ‖x‖}
  have ca : IsCompact A := cm.inter_right (isClosed_le continuous_norm continuous_const)
  have cb : IsCompact B := cm.inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨l,cl,lp,li,lb⟩ := separating_radius ci (co.union cb) origin (Set.disjoint_union_right.mpr ⟨io,im⟩)
  have clear : Disjoint (radial (I ∪ A)) O := by
    rw [radial_union_eq]
    exact Set.disjoint_union_left.mpr ⟨io,mo⟩
  obtain ⟨u,cu,up,ua,uo⟩ := separating_radius (ci.union ca) co (Or.inl origin) clear
  let rho (d : Space) := max (l d) (min r (u d))
  have pos (d) : 0 < rho d := (lp d).trans_le (le_max_left _ _)
  have cont : Continuous rho := cl.continuous.max (continuous_const.min cu.continuous)
  let H : Space ≃ₜ Space := {
    toFun := fun x => (rho (rayDirection x))⁻¹ • x
    invFun := fun x => rho (rayDirection x) • x
    left_inv := fun x => by dsimp only; rw [positive_ray_direction (inv_pos.mpr (pos _)),smul_inv_smul₀ (pos _).ne']
    right_inv := fun x => by dsimp only; rw [positive_ray_direction (pos _),inv_smul_smul₀ (pos _).ne']
    continuous_toFun := continuous_radial_scale _ (cont.inv₀ fun d => (pos d).ne')
    continuous_invFun := continuous_radial_scale _ cont }
  have val (x : Space) : ‖H x‖ = ‖x‖ / rho (rayDirection x) := by
    change ‖(rho (rayDirection x))⁻¹ • x‖ = _
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (pos _).le,div_eq_inv_mul]
  have rep (x : Space) : x = ‖x‖ • rayDirection x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm
  refine ⟨H,?_,?_,?_,?_⟩
  · intro x hx
    rw [mem_ball_zero_iff,val,div_lt_one (pos _)]
    exact (li _ _ hx (rep _)).trans_le (le_max_left _ _)
  · intro x hx hit
    have small : ‖H x‖ ≤ 1 := mem_closedBall_zero_iff.mp hit
    rw [val,div_le_one (pos _)] at small
    exact (not_lt_of_ge small) (max_lt (lb _ x (Or.inl hx) (rep _))
      ((min_le_right _ _).trans_lt (uo _ x hx (rep _))))
  · intro x s hs
    rcases hs.eq_or_lt with h|h
    · subst s
      simp [H]
    · change (rho (rayDirection (s • x)))⁻¹ • (s • x) = _
      rw [positive_ray_direction h,smul_comm]; rfl
  · intro x hx
    rcases lt_trichotomy ‖x‖ r with lt|eq|gt
    · have hu := ua _ x (Or.inr (show x ∈ A from ⟨hx,lt.le⟩)) (rep _)
      have smaller : ‖H x‖ < 1 := by
        rw [val,div_lt_one (pos _)]
        exact (lt_min lt hu).trans_le (le_max_right _ _)
      simp [smaller,lt,smaller.ne,lt.ne,not_lt_of_ge lt.le,not_lt_of_ge smaller.le]
    · have hl := lb _ x (Or.inr (show x ∈ B from ⟨hx,eq.ge⟩)) (rep _)
      have hu := ua _ x (Or.inr (show x ∈ A from ⟨hx,eq.le⟩)) (rep _)
      rw [eq] at hl hu
      have level : ‖H x‖ = 1 := by
        rw [val,eq,show rho (rayDirection x) = r by simp [rho,min_eq_left hu.le,max_eq_right hl.le],div_self rp.ne']
      simp [level,eq]
    · have hl := lb _ x (Or.inr (show x ∈ B from ⟨hx,gt.le⟩)) (rep _)
      have bigger : 1 < ‖H x‖ := by
        rw [val,one_lt_div (pos _)]
        exact max_lt hl ((min_le_left _ _).trans_lt gt)
      simp [bigger,gt,bigger.ne',gt.ne',not_lt_of_ge bigger.le,not_lt_of_ge gt.le]

theorem erase_clear_rail_excursions {I O : Set Space} {f : Time → Space} {r : ℝ}
    (ci : IsCompact I) (co : IsCompact O) (cf : Continuous f) (rp : 0 < r)
    (inside : I ⊆ ball 0 r) (outside : O ⊆ (closedBall 0 r)ᶜ)
    {U V : Set Time} (cu : IsCompact U) (cv : IsCompact V) (cover : ∀ t, t ∈ U ∨ t ∈ V)
    (clear : Disjoint (radial (f '' U)) (O ∪ (f '' V ∩ {x | r ≤ ‖x‖}))) :
    ∃ H : Space ≃ₜ Space, MapsTo H I (ball 0 1) ∧ MapsTo H O (closedBall 0 1)ᶜ ∧
      (∀ t ∈ U, ‖H (f t)‖ < 1) ∧ ∀ t, ‖H (f t)‖ = 1 ↔ t ∈ V ∧ ‖f t‖ = r := by
  let L := insert 0 I
  have lc : IsCompact L := ci.insert 0
  have left {x : Space} (hx : x ∈ radial L) : ‖x‖ < r := by
    obtain ⟨z,hz,le⟩ := norm_le_of_radial hx
    rcases hz with h|h
    · subst z
      exact le.trans_lt (by simpa using! rp)
    · exact le.trans_lt (mem_ball_zero_iff.mp (inside h))
  have right {x : Space} (hx : x ∈ O) : r < ‖x‖ := lt_of_not_ge (fun h => outside hx (mem_closedBall_zero_iff.mpr h))
  have c := Set.disjoint_union_right.mp clear
  have io : Disjoint (radial (L ∪ f '' U)) O := by
    rw [radial_union_eq,Set.disjoint_union_left]
    exact ⟨disjoint_left.mpr (fun x hx ox => (lt_asymm (left hx) (right ox))),c.1⟩
  have im : Disjoint (radial (L ∪ f '' U)) (f '' V ∩ {x | r ≤ ‖x‖}) := by
    rw [radial_union_eq,Set.disjoint_union_left]
    exact ⟨disjoint_left.mpr (fun x hx mx => (not_le_of_gt (left hx)) mx.2),c.2⟩
  have mo : Disjoint (radial (f '' V ∩ {x | ‖x‖ ≤ r})) O := by
    refine disjoint_left.mpr (fun x hx ox => ?_)
    obtain ⟨z,hz,le⟩ := norm_le_of_radial hx
    exact (not_le_of_gt (right ox)) (le.trans hz.2)
  obtain ⟨H,ih,oh,_,mark⟩ := separator_preserving_marked_levels
    (lc.union (cu.image cf)) co (cv.image cf) (Or.inl (mem_insert 0 _)) rp io im mo
  have erase (t) (ht : t ∈ U) : ‖H (f t)‖ < 1 :=
    mem_ball_zero_iff.mp (ih (Or.inr (mem_image_of_mem f ht)))
  refine ⟨H,fun x hx => ih (Or.inl (mem_insert_of_mem 0 hx)),oh,erase,?_⟩
  intro t
  by_cases hv : t ∈ V
  · simpa [hv] using! (mark _ (mem_image_of_mem f hv)).2.1
  · have lt := erase t ((cover t).resolve_right hv)
    simp [hv,lt.ne]

end
end Trefoil.Tangle.BandTrim

namespace Trefoil.Tangle.BandTrim
open Set Metric Topology
noncomputable section

private theorem radial_boundary_rigid {D : Set Space} {r : ℝ} (rp : 0 < r)
    (bound : ∀ z ∈ D, ‖z‖ ≤ r) {y : Space} (mem : y ∈ radial D) (ge : r ≤ ‖y‖) :
    y ∈ D ∧ ‖y‖ = r := by
  obtain ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩ := mem
  change r ≤ ‖t • z‖ at ge
  rw [norm_smul,Real.norm_of_nonneg ht.1] at ge
  have one : t = 1 := ht.2.eq_of_not_lt fun lt =>
    (not_le_of_gt ((mul_le_mul_of_nonneg_left (bound z hz) ht.1).trans_lt
      (mul_lt_of_lt_one_left rp lt))) ge
  subst t
  change (1:ℝ) • z ∈ D ∧ ‖(1:ℝ) • z‖ = r
  simpa using! And.intro hz (le_antisymm (bound z hz) (by simpa using! ge))

theorem strictify_weak_marked_separator {I O M : Set Space} {r : ℝ}
    (ci : IsCompact I) (co : IsCompact O) (cm : IsCompact M) (rp : 0 < r)
    (inner : ∀ x ∈ I, ‖x‖ ≤ r) (outer : ∀ x ∈ O, r ≤ ‖x‖) (apart : Disjoint I O)
    (off : ∀ x ∈ M, ‖x‖ = r → x ∉ I ∪ O) :
    ∃ H : Space ≃ₜ Space, MapsTo H I (ball 0 1) ∧ MapsTo H O (closedBall 0 1)ᶜ ∧
      ∀ x ∈ M, (‖H x‖ < 1 ↔ ‖x‖ < r) ∧ (‖H x‖ = 1 ↔ ‖x‖ = r) ∧
        (1 < ‖H x‖ ↔ r < ‖x‖) := by
  let L := insert 0 I
  have bound (x) (hx : x ∈ L) : ‖x‖ ≤ r := by
    rcases hx with eq|h
    · simpa [eq] using! rp.le
    · exact inner _ h
  have nonzero {x : Space} (eq : ‖x‖ = r) : x ≠ 0 := fun zero => rp.ne (by simpa [zero] using! eq)
  have first : Disjoint (radial L) O := by
    intro x a b y hy
    have ⟨mem,eq⟩ := radial_boundary_rigid rp bound (a hy) (outer _ (b hy))
    exact disjoint_left.mp apart (mem.resolve_left (nonzero eq)) (b hy)
  have second : Disjoint (radial L) (M ∩ {x | r ≤ ‖x‖}) := by
    refine disjoint_left.mpr (fun y hy hm => ?_)
    obtain ⟨mem,eq⟩ := radial_boundary_rigid rp bound hy hm.2
    exact off y hm.1 eq (Or.inl (mem.resolve_left (nonzero eq)))
  have third : Disjoint (radial (M ∩ {x | ‖x‖ ≤ r})) O := by
    refine disjoint_left.mpr (fun y hy yo => ?_)
    obtain ⟨mem,eq⟩ := radial_boundary_rigid rp (fun z (hz : z ∈ M ∩ {x | ‖x‖ ≤ r}) => hz.2) hy (outer _ yo)
    exact off y mem.1 eq (Or.inr yo)
  obtain ⟨H,inside,outside,_,mark⟩ := separator_preserving_marked_levels
    (ci.insert 0) co cm (mem_insert 0 I) rp first second third
  exact ⟨H,fun x hx => inside (mem_insert_of_mem 0 hx),outside,mark⟩

end
end Trefoil.Tangle.BandTrim
