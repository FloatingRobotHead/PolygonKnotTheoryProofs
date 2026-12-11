import TrexagonCompat
import PrivateSphereLinear

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem PrivateCut.sphere_through_marked_graph
    {K : AnalyticKnot} {a l r b a' l' r' b' : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a' l' r' b' G) (noHexagon : ¬HasTrefoilHexagon K)
    (H : Space ≃ₜ Space) (J L : Space ≃L[ℝ] Space)
    (first : H '' closedArc K a l=closedArc K a' l')
    (second : H '' closedArc K r b=closedArc K r' b')
    (fullReturn : ∀q∈Icc (0:ℝ) 1,
      H (edge (K.curve a) (K.curve b) q)=edge (K.curve a') (K.curve b') q)
    (direction : J (K.curve b-K.curve a)=K.curve b'-K.curve a')
    {d ε : ℝ} (hd : d∈Ioo (0:ℝ) 1) (ep : 0<ε)
    (core : ∀y∈ball (edge (K.curve a) (K.curve b) d) ε,
      H y=H (edge (K.curve a) (K.curve b) d)+
        J (y-edge (K.curve a) (K.curve b) d)) :
    ∃ (F : Space ≃ₜ Space) (R c δ : ℝ),0<R ∧ c∈Ioo (0:ℝ) 1 ∧ 0<δ ∧
      MapsTo F (closedArc K a l) (ball 0 R) ∧
      MapsTo F (closedArc K r b) (closedBall 0 R)ᶜ ∧
      (F ⁻¹' sphere 0 R) ∩ (edge (K.curve a) (K.curve b) '' Icc (0:ℝ) 1)=
        {edge (K.curve a) (K.curve b) d} ∧
      (∀y∈ball (edge (K.curve a) (K.curve b) d) δ,
        F y=L (y-edge (K.curve a) (K.curve b) d)+c • L (K.curve b-K.curve a)) ∧
      R=c*‖L (K.curve b-K.curve a)‖ := by
  let M := J.symm.trans L
  obtain ⟨F,R,c,η,Rp,cp,ηp,firstF,secondF,single,patch,radius⟩ :=
    cut.sphere_crossing_return_with_linear_germ noHexagon M hd
  let X := edge (K.curve a) (K.curve b) d
  let Y := edge (K.curve a') (K.curve b') d
  have atX : H X=Y := fullReturn d (Ioo_subset_Icc_self hd)
  have near : ∀ᶠy in 𝓝 X,H y∈ball Y η :=
    H.continuous.continuousAt.eventually (atX.symm ▸ ball_mem_nhds Y ηp)
  obtain ⟨δ,δp,inside⟩ := Metric.mem_nhds_iff.mp near
  have directionM : M (K.curve b'-K.curve a')=L (K.curve b-K.curve a) := by
    change L (J.symm (K.curve b'-K.curve a'))=_
    rw [←direction,J.symm_apply_apply]
  refine ⟨H.trans F,R,c,min ε δ,Rp,cp,lt_min ep δp,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact firstF (first ▸ mem_image_of_mem H hy)
  · intro y hy
    exact secondF (second ▸ mem_image_of_mem H hy)
  · ext y
    constructor
    · rintro ⟨onSphere,q,hq,rfl⟩
      have mapped : H (edge (K.curve a) (K.curve b) q)∈
          (F ⁻¹' sphere 0 R) ∩ (edge (K.curve a') (K.curve b') '' Icc (0:ℝ) 1) :=
        ⟨onSphere,q,hq,(fullReturn q hq).symm⟩
      rw [single,mem_singleton_iff] at mapped
      exact H.injective (mapped.trans atX.symm)
    · rintro rfl
      have point : Y∈(F ⁻¹' sphere 0 R) ∩
          (edge (K.curve a') (K.curve b') '' Icc (0:ℝ) 1) := by
        rw [single]
        exact mem_singleton _
      refine ⟨?_,d,Ioo_subset_Icc_self hd,rfl⟩
      simpa only [mem_preimage,Homeomorph.trans_apply,fullReturn d (Ioo_subset_Icc_self hd)] using! point.1
  · intro y hy
    change F (H y)=_
    rw [patch (H y) (inside (ball_subset_ball (min_le_right ε δ) hy)),
      core y (ball_subset_ball (min_le_left ε δ) hy),atX,add_sub_cancel_left,directionM]
    change L (J.symm (J (y-X)))+c • L (K.curve b-K.curve a)=_
    rw [J.symm_apply_apply]
  · rwa [directionM] at radius

end
end Trefoil.OneHole.Extraction
