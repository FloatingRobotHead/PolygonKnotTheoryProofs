import TrexagonCompat
import Trefoil.SharedRulingBranch

namespace Trefoil
open Set Filter
open scoped Topology

theorem moving_line_tangent_equation (K : AnalyticKnot) {a : ℝ} {e u z : ℝ → ℝ}
    (he : DifferentiableAt ℝ e a) (hu : DifferentiableAt ℝ u a)
    (hz : DifferentiableAt ℝ z a)
    (inc : ∀ᶠ h in 𝓝 a, K.curve (u h) = edge (K.curve h) (K.curve (e h)) (z h)) :
    deriv u a • deriv K.curve (u a) =
      (1-z a) • deriv K.curve a + z a • (deriv e a • deriv K.curve (e a)) +
        deriv z a • (K.curve (e a) - K.curve a) := by
  have dK (h : ℝ) := (K.analytic h trivial).differentiableAt.hasDerivAt
  have left := (dK (u a)).scomp a hu.hasDerivAt
  have right := (((hasDerivAt_const a (1:ℝ)).sub hz.hasDerivAt).smul (dK a)).add
    (hz.hasDerivAt.smul ((dK (e a)).scomp a he.hasDerivAt))
  have eq := left.unique (right.congr_of_eventuallyEq inc)
  rw [eq]
  simp only [Pi.sub_apply,zero_sub,neg_smul,smul_sub,Function.comp_apply]
  abel

theorem TracksTransverseHits.finite_ordered_branches {K : AnalyticKnot} {a t : ℝ}
    (tracks : TracksTransverseHits K a t) {ι : Type*} [Finite ι]
    (p : ι → Space) (endpoint : ∀ j, p j 0 = t) (nz : ∀ j, p j 2 ≠ 0)
    (hit : ∀ j, K.curve (p j 1) = edge (K.curve a) (K.curve t) (p j 2))
    (tr : ∀ j, transverseHit K a t (p j 1)) :
    ∃ (e : ℝ → ℝ) (b : ι → ℝ → Space), e a = t ∧ AnalyticAt ℝ e a ∧
      (∀ j, b j a = p j ∧ AnalyticAt ℝ (b j) a) ∧
      (∀ᶠ h in 𝓝 a, (∀ j, b j h 0 = e h ∧
        K.curve (b j h 1) = edge (K.curve h) (K.curve (e h)) (b j h 2)) ∧
        ∀ j k, (p j 1 < p k 1 → b j h 1 < b k h 1) ∧
          (p j 2 < p k 2 → b j h 2 < b k h 2)) ∧
      ∀ j, deriv (fun h => b j h 1) a • deriv K.curve (p j 1) =
        (1-p j 2) • deriv K.curve a + p j 2 • (deriv e a • deriv K.curve t) +
          deriv (fun h => b j h 2) a • (K.curve t - K.curve a) := by
  classical
  obtain ⟨e,atE,ae,branches⟩ := tracks
  choose b base an along _ using fun j => branches (p j) (endpoint j) (nz j) (hit j) (tr j)
  have coord (j : ι) (k : Fin 3) : AnalyticAt ℝ (fun h => b j h k) a :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt _).comp (an j)
  have order (j k : ι) (m : Fin 3) :
      ∀ᶠ h in 𝓝 a, p j m < p k m → b j h m < b k h m := by
    by_cases lt : p j m < p k m
    · exact ((coord j m).continuousAt.eventually_lt (coord k m).continuousAt
        (by simpa only [base] using! lt)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (lt h).elim)
  refine ⟨e,b,atE,ae,fun j => ⟨base j,an j⟩,?_,?_⟩
  · exact (eventually_all.mpr along).and (eventually_all.mpr (fun j =>
      eventually_all.mpr (fun k => (order j k 1).and (order j k 2))))
  · intro j
    have eq := moving_line_tangent_equation K ae.differentiableAt (coord j 1).differentiableAt
      (coord j 2).differentiableAt ((along j).mono (fun _ h => h.2))
    simpa only [base,atE] using! eq

end Trefoil
