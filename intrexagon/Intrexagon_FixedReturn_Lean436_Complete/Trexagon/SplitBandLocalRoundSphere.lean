import TrexagonCompat
import SplitBandOriginalReturn

namespace Trefoil.SplitBand
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem separating_sphere_fixed_near_return {S T tail : Set Space} {B : Space}
    (hs : IsCompact S) (ht : IsClosed T) (sn : S.Nonempty) (mark : B∈T)
    (terminal : tail⊆T) (clear : Disjoint (radial S) T)
    (rayClear : ∀ u : ℝ, 0<u → u • B∉radial S) {η : ℝ} (ηpos : 0<η) :
    ∃ r>0, ∃ δ∈Ioo (0:ℝ) η, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∈T → H t x=x) ∧
      (∀ t x, x∈ball ((r/‖B‖) • B) δ → H t x=x) ∧
      H 1 '' S⊆ball 0 r ∧ Disjoint (closedBall 0 r) T ∧
      (r/‖B‖) • B∈returnSegment B ∧
      sphere 0 r ∩ (H 1 '' (returnSegment B ∪ tail)) = {(r/‖B‖) • B} := by
  obtain ⟨x,hx⟩ := sn
  have zin : (0:Space)∈radial S := ⟨(0,x),⟨by simp,hx⟩,by simp⟩
  have outside : (0:Space)∈Tᶜ := fun h => Set.disjoint_left.mp clear zin h
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp (ht.isOpen_compl.mem_nhds outside)
  let r := d/2
  have rp : 0<r := half_pos dp
  have safe : Disjoint (closedBall 0 r) T := by
    apply Set.disjoint_left.mpr
    intro y hy h
    exact inside ((show dist y 0≤r from hy).trans_lt (half_lt_self dp)) h
  have br : r<‖B‖ := lt_of_not_ge
    (fun h => Set.disjoint_left.mp safe (mem_closedBall_zero_iff.mpr h) mark)
  have bp := rp.trans br
  let X := (r/‖B‖) • B
  have Xoff : X∉radial S := rayClear (r/‖B‖) (div_pos rp bp)
  obtain ⟨q,qp,nearX⟩ := Metric.mem_nhds_iff.mp
    ((radial_compact hs).isClosed.isOpen_compl.mem_nhds Xoff)
  let δ := min (q/2) (η/2)
  have δp : 0<δ := lt_min (half_pos qp) (half_pos ηpos)
  have δq : δ<q := (min_le_left ..).trans_lt (half_lt_self qp)
  have δη : δ<η := (min_le_right ..).trans_lt (half_lt_self ηpos)
  let patch := closedBall X δ
  have patchClear : Disjoint (radial S) patch := by
    apply Set.disjoint_left.mpr
    intro y hy hp
    exact nearX ((show dist y X≤δ from hp).trans_lt δq) hy
  let U := T∪patch
  obtain ⟨H,cf,ci,start,fixed,core,shrunk⟩ := radial_split_preserving_return hs
    (ht.union isClosed_closedBall) ⟨x,hx⟩ (show U.Nonempty from ⟨B,Or.inl mark⟩)
    (disjoint_union_right.mpr ⟨clear,patchClear⟩) rp
  refine ⟨r,rp,δ,⟨δp,δη⟩,H,cf,ci,start,
    fun t y hy => fixed t y (Or.inl hy),
    fun t y hy => fixed t y (Or.inr (ball_subset_closedBall hy)),shrunk,safe,?_,?_⟩
  · exact ⟨r/‖B‖,⟨(div_pos rp bp).le,(div_le_one bp).mpr br.le⟩,rfl⟩
  · have fixTail : H 1 '' tail=tail := by
      simpa using! (image_congr (f:=⇑(H 1)) (g:=id)
        (fun y hy => fixed 1 y (Or.inl (terminal hy))))
    rw [image_union,core 1 B (Or.inl mark),fixTail]
    ext y
    constructor
    · rintro ⟨hy,(⟨u,hu,rfl⟩|htail)⟩
      · have e := mem_sphere_zero_iff_norm.mp hy
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1] at e
        have eq : u=r/‖B‖ := (eq_div_iff bp.ne').mpr e
        exact congrArg (fun s : ℝ => s • B) eq
      · exact (Set.disjoint_left.mp safe (sphere_subset_closedBall hy) (terminal htail)).elim
    · rintro rfl
      have up : 0≤r/‖B‖ := div_nonneg rp.le bp.le
      constructor
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg up,
          div_mul_cancel₀ _ bp.ne']
      · exact Or.inl ⟨_,⟨up,(div_le_one bp).mpr br.le⟩,rfl⟩

end
end Trefoil.SplitBand
