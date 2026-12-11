import TrexagonCompat
import PrivateSphereAtMark
import SplitnessTransfer

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private Trefoil.OneHole.corner_one
  Trefoil.OneHole.edge_reversed from SplitnessTransfer
noncomputable section

theorem fixed_sphere_near_truncation (F : Space ≃ₜ Space) (S T : Set Space)
    (X A B P Q : Space) {r u : ℝ}
    (first : MapsTo F (S∪Tangle.cornerArc X A P u '' Icc (-1:ℝ) 1) (ball 0 r))
    (second : MapsTo F (T∪Tangle.cornerArc X B Q u '' Icc (-1:ℝ) 1) (closedBall 0 r)ᶜ) :
    ∀ᶠ h in 𝓝 u,
      MapsTo F (S∪Tangle.cornerArc X A P h '' Icc (-1:ℝ) 1) (ball 0 r) ∧
      MapsTo F (T∪Tangle.cornerArc X B Q h '' Icc (-1:ℝ) 1) (closedBall 0 r)ᶜ := by
  have stays (U V : Space) (W : Set Space) (op : IsOpen W)
      (conf : ∀ x∈Icc (-1:ℝ) 1, F (Tangle.cornerArc X U V u x)∈W) :
      ∀ᶠ h in 𝓝 u, ∀ x∈Icc (-1:ℝ) 1, F (Tangle.cornerArc X U V h x)∈W := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have c : Continuous (fun z : ℝ × ℝ => F (Tangle.cornerArc X U V z.1 z.2)) := by
      apply F.continuous.comp
      unfold Tangle.cornerArc
      fun_prop
    exact c.continuousAt.eventually (op.mem_nhds (conf x hx))
  have left := stays A P _ isOpen_ball (fun x hx => first (Or.inr ⟨x,hx,rfl⟩))
  have right := stays B Q _ isClosed_closedBall.isOpen_compl
    (fun x hx => second (Or.inr ⟨x,hx,rfl⟩))
  filter_upwards [left,right] with h hl hr
  constructor
  · rintro y (hy|⟨x,hx,rfl⟩)
    · exact first (Or.inl hy)
    · exact hl x hx
  · rintro y (hy|⟨x,hx,rfl⟩)
    · exact second (Or.inl hy)
    · exact hr x hx

theorem PrivateCut.sphere_for_corners_near_one {K : AnalyticKnot}
    {a l r b : ℝ} {C : GoodCut K} (cut : PrivateCut K a l r b C)
    (noHexagon : ¬HasTrefoilHexagon K) {d : ℝ} (hd : d∈Ioo (0:ℝ) 1)
    (X : Space) :
    ∃ (F : Space ≃ₜ Space) (r₀ c δ : ℝ), 0<r₀ ∧ c∈Ioo (0:ℝ) 1 ∧ 0<δ ∧
      (F ⁻¹' sphere 0 r₀) ∩ (edge (K.curve a) (K.curve b) '' Icc 0 1)=
        {edge (K.curve a) (K.curve b) d} ∧
      (∀ y∈ball (edge (K.curve a) (K.curve b) d) δ,
        F y=y-edge (K.curve a) (K.curve b) d+c • (K.curve b-K.curve a)) ∧
      ∀ᶠ h in 𝓝 (1:ℝ),
        MapsTo F (K.curve '' Icc a l ∪
          Tangle.cornerArc X (K.curve a) (K.curve l) h '' Icc (-1:ℝ) 1) (ball 0 r₀) ∧
        MapsTo F (K.curve '' Icc r b ∪
          Tangle.cornerArc X (K.curve b) (K.curve r) h '' Icc (-1:ℝ) 1) (closedBall 0 r₀)ᶜ := by
  obtain ⟨F,r₀,c,δ,rp,cp,dp,first,second,cross,patch⟩ :=
    cut.sphere_crossing_prescribed_return_mark noHexagon hd
  refine ⟨F,r₀,c,δ,rp,cp,dp,cross,patch,?_⟩
  apply fixed_sphere_near_truncation F _ _ X (K.curve a) (K.curve b) (K.curve l) (K.curve r)
  · simpa only [Trefoil.OneHole.corner_one,
      Trefoil.OneHole.edge_reversed (K.curve a) (K.curve l),closedArc,shortcut] using first
  · simpa only [Trefoil.OneHole.corner_one,closedArc,shortcut] using! second

end
end Trefoil.OneHole.Extraction
