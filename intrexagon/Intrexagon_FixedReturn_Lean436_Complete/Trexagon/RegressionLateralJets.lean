import TrexagonCompat
import Trefoil.ClassifiedLoss
import TangentFamilyJets

namespace Trefoil
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace OneHole.Extraction.RegressionHit

theorem tracked_tangent_family {K : AnalyticKnot} {a t u z : ℝ}
    {R : FullLineTracking K a t} (G : RegressionHit R) (P : TrackedHit R u z) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c a ∧
      c a=G.c a*(1-z/G.z) ∧
      ∀ᶠ s in 𝓝 a,
        K.curve (P.g s)=K.curve (G.branch.g s)+c s • deriv K.curve (G.branch.g s) := by
  let c (s : ℝ) := G.c s*(1-P.h s/G.branch.h s)
  have nonzero : G.branch.h a≠0 := by rw [G.branch.location]; exact G.offAnchor
  refine ⟨c,G.analytic.mul (analyticAt_const.sub (P.ah.div G.branch.ah nonzero)),?_,?_⟩
  · simp only [c,P.location,G.branch.location]
  filter_upwards [G.tangentLine,G.branch.incidence,P.incidence,
    G.branch.ah.continuousAt.eventually_ne nonzero] with s tangent focal hit hn
  apply (smul_right_injective Space hn)
  change G.branch.h s • K.curve (P.g s)=G.branch.h s •
    (K.curve (G.branch.g s)+c s • deriv K.curve (G.branch.g s))
  have coeff : G.branch.h s*c s=(G.branch.h s-P.h s)*G.c s := by
    dsimp [c]
    field_simp
    <;> ring
  calc
    _= (G.branch.h s-P.h s) • K.curve s+
        P.h s • K.curve (G.branch.g s) := by
          rw [hit,focal]
          unfold edge
          module
    _=G.branch.h s • (K.curve (G.branch.g s)+c s • deriv K.curve (G.branch.g s)) := by
      rw [tangent,smul_add,smul_add,smul_smul,smul_smul,coeff]
      module

theorem tracked_lateral_jets {K : AnalyticKnot} {a t u z : ℝ}
    {R : FullLineTracking K a t} (G : RegressionHit R) (P : TrackedHit R u z)
    (lateral : ¬FocalCoordinate K R.endpoint a z) (different : z≠G.z) :
    G.frame.frame (deriv K.curve u) 1≠0 ∧
    G.frame.frame (deriv K.curve u) 2=0 ∧
    G.frame.frame (deriv (deriv K.curve) u) 2=
      (G.frame.frame (deriv K.curve u) 1)^2/(G.c a*(1-z/G.z)) := by
  obtain ⟨c,ac,ca,inc⟩ := G.tracked_tangent_family P
  have cn : c a≠0 := by
    rw [ca]
    apply mul_ne_zero G.nonzero
    intro zero
    have ratio : z/G.z=1 := by linarith
    exact different ((div_eq_one_iff_eq G.offAnchor).mp ratio)
  simpa only [ca] using! tangent_family_lateral_jets K G.frame P.ag G.branch.ag ac
    P.source G.branch.source inc (P.lateral lateral).1 G.moving cn

end OneHole.Extraction.RegressionHit
end
end Trefoil
