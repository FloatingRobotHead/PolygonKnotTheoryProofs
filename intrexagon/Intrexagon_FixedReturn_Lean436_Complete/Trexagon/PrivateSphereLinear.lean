import TrexagonCompat
import PrivateCutLinearTransport
import PrivateSphereCorners

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private Trefoil.OneHole.corner_one Trefoil.OneHole.edge_reversed from SplitnessTransfer
noncomputable section

theorem PrivateCut.sphere_crossing_return_with_linear_germ {K : AnalyticKnot}
    {a l r b : ℝ} {C : GoodCut K} (cut : PrivateCut K a l r b C)
    (noHexagon : ¬HasTrefoilHexagon K) (L : Space ≃L[ℝ] Space)
    {d : ℝ} (hd : d∈Ioo (0:ℝ) 1) :
    ∃ (H : Space ≃ₜ Space) (r₀ c δ : ℝ), 0<r₀ ∧ c∈Ioo (0:ℝ) 1 ∧ 0<δ ∧
      MapsTo H (closedArc K a l) (ball 0 r₀) ∧
      MapsTo H (closedArc K r b) (closedBall 0 r₀)ᶜ ∧
      (H ⁻¹' sphere 0 r₀) ∩ (edge (K.curve a) (K.curve b) '' Icc 0 1)=
        {edge (K.curve a) (K.curve b) d} ∧
      (∀ y∈ball (edge (K.curve a) (K.curve b) d) δ,
        H y=L (y-edge (K.curve a) (K.curve b) d)+c • L (K.curve b-K.curve a)) ∧
      r₀=c*‖L (K.curve b-K.curve a)‖ := by
  have nh : ¬HasTrefoilHexagon (linearKnot K L) := fun h => noHexagon
    ((hasTrefoilHexagon_affine_iff K L.toLinearEquiv.toAffineEquiv).mp h)
  obtain ⟨F,r₀,c,η,rp,cp,ep,first,second,cross,patch⟩ :=
    (cut.linear L).sphere_crossing_prescribed_return_mark nh hd
  let Q := edge (K.curve a) (K.curve b) d
  have point : edge ((linearKnot K L).curve a) ((linearKnot K L).curve b) d=L Q :=
    edge_linear L _ _ d
  obtain ⟨δ,dp,near⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x:=Q)) η ep
  let H := L.toHomeomorph.trans F
  have exactPatch : ∀ y∈ball Q δ, H y=L (y-Q)+c • L (K.curve b-K.curve a) := by
    intro y hy
    have close : L y∈ball (edge ((linearKnot K L).curve a) ((linearKnot K L).curve b) d) η := by
      rw [point]
      exact near hy
    change F (L y)=_
    rw [patch (L y) close,point]
    simp only [linearKnot_curve,map_sub]
  have exactCross : (H ⁻¹' sphere 0 r₀) ∩ (edge (K.curve a) (K.curve b) '' Icc 0 1)={Q} := by
    ext y
    constructor
    · rintro ⟨hy,u,hu,rfl⟩
      have hit : L (edge (K.curve a) (K.curve b) u)∈
          (F ⁻¹' sphere 0 r₀) ∩
            (edge ((linearKnot K L).curve a) ((linearKnot K L).curve b) '' Icc 0 1) :=
        ⟨hy,u,hu,edge_linear L _ _ u⟩
      rw [cross,point] at hit
      exact L.injective hit
    · rintro rfl
      have hit : L Q∈(F ⁻¹' sphere 0 r₀) ∩
          (edge ((linearKnot K L).curve a) ((linearKnot K L).curve b) '' Icc 0 1) := by
        rw [cross,point]
        exact mem_singleton _
      exact ⟨hit.1,d,Ioo_subset_Icc_self hd,rfl⟩
  refine ⟨H,r₀,c,δ,rp,cp,dp,?_,?_,exactCross,exactPatch,?_⟩
  · intro y hy
    apply first
    rw [closedArc_linear]
    exact mem_image_of_mem _ hy
  · intro y hy
    apply second
    rw [closedArc_linear]
    exact mem_image_of_mem _ hy
  · have member : Q∈(H ⁻¹' sphere 0 r₀) ∩ (edge (K.curve a) (K.curve b) '' Icc 0 1) := by
      rw [exactCross]
      exact mem_singleton _
    have normEq : ‖H Q‖=r₀ := mem_sphere_zero_iff_norm.mp member.1
    rw [exactPatch Q (mem_ball_self dp),sub_self,map_zero,zero_add,norm_smul,
      Real.norm_eq_abs,abs_of_pos cp.1] at normEq
    exact normEq.symm

theorem PrivateCut.sphere_for_corners_with_linear_germ {K : AnalyticKnot}
    {a l r b : ℝ} {C : GoodCut K} (cut : PrivateCut K a l r b C)
    (noHexagon : ¬HasTrefoilHexagon K) (L : Space ≃L[ℝ] Space)
    {d : ℝ} (hd : d∈Ioo (0:ℝ) 1) (X : Space) :
    ∃ (H : Space ≃ₜ Space) (r₀ c δ : ℝ), 0<r₀ ∧ c∈Ioo (0:ℝ) 1 ∧ 0<δ ∧
      (H ⁻¹' sphere 0 r₀) ∩ (edge (K.curve a) (K.curve b) '' Icc 0 1)=
        {edge (K.curve a) (K.curve b) d} ∧
      (∀ y∈ball (edge (K.curve a) (K.curve b) d) δ,
        H y=L (y-edge (K.curve a) (K.curve b) d)+c • L (K.curve b-K.curve a)) ∧
      r₀=c*‖L (K.curve b-K.curve a)‖ ∧
      ∀ᶠ h in 𝓝 (1:ℝ),
        MapsTo H (K.curve '' Icc a l ∪
          Tangle.cornerArc X (K.curve a) (K.curve l) h '' Icc (-1:ℝ) 1) (ball 0 r₀) ∧
        MapsTo H (K.curve '' Icc r b ∪
          Tangle.cornerArc X (K.curve b) (K.curve r) h '' Icc (-1:ℝ) 1) (closedBall 0 r₀)ᶜ := by
  obtain ⟨H,r₀,c,δ,rp,cp,dp,first,second,cross,patch,normEq⟩ :=
    cut.sphere_crossing_return_with_linear_germ noHexagon L hd
  refine ⟨H,r₀,c,δ,rp,cp,dp,cross,patch,normEq,?_⟩
  apply fixed_sphere_near_truncation H _ _ X (K.curve a) (K.curve b) (K.curve l) (K.curve r)
  · simpa only [Trefoil.OneHole.corner_one,
      Trefoil.OneHole.edge_reversed (K.curve a) (K.curve l),closedArc,shortcut] using first
  · simpa only [Trefoil.OneHole.corner_one,closedArc,shortcut] using! second

end
end Trefoil.OneHole.Extraction
