import TrexagonCompat
import MarkedChordFamily
import TransferProgress
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Trefoil.OneHole.Extraction
open Set
open scoped NNReal

private theorem extend_marked_displacement {ι : Type*} (F G : ι → Space) {k : ℝ≥0}
    (small : lipschitzExtensionConstant Space * k < 1)
    (bound : ∀ p q, dist (G p - F p) (G q - F q) ≤ k * dist (F p) (F q)) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ ∀ p, H 1 (F p) = G p := by
  classical
  let d (x : Space) := if h : x ∈ range F then G h.choose - x else 0
  have atPoint (p : ι) : d (F p) = G p - F p := by
    have h := mem_range_self p (f := F)
    have est := bound h.choose p
    have same := h.choose_spec
    rw [same, dist_self, mul_zero] at est
    simpa only [d, dif_pos h] using! dist_le_zero.mp est
  have lip : LipschitzOnWith k d (range F) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    simpa only [atPoint] using! bound p q
  obtain ⟨g,lg,extend⟩ := lip.extend_finite_dimension
  obtain ⟨H,cf,ci,move⟩ := small_displacement_motion small lg
  refine ⟨H,cf,ci,fun x => by simp [move],?_⟩
  intro p
  rw [move, ← extend (mem_range_self p), atPoint]
  simp

inductive SmoothingMark (σ : Type*) where
  | loop (label : Bool) (u : AddCircle (3 : ℝ))
  | attachment (face : Bool) (u : Time)
  | spectator (site : σ) (endpoint : Fin 4)

noncomputable def chartMark {K : AnalyticKnot} {E : CrossingWindow K} (C : Tangle.MarkedCrossingChart E)
    (s : ℝ) (exchange : Bool) {σ : Type*} (spectators : σ → Fin 4 → Space) :
    SmoothingMark σ → Space
  | .loop e u => C.smoothingCircle s (if e then !exchange else exchange) u
  | .attachment e u => C.endCap s (Tangle.MarkedCrossingChart.face e) u
  | .spectator j n => spectators j n

theorem marked_smoothing_motion_of_displacement {K : AnalyticKnot} {E : CrossingWindow K}
    (C : Tangle.MarkedCrossingChart E) (s : ℝ) (exchange : Bool) {σ : Type*}
    (spectators : σ → Fin 4 → Space) (F : SmoothingMark σ → Space)
    {a l r b : ℝ}
    (early : range (fun u => F (.loop false u)) = closedArc K a l)
    (late : range (fun u => F (.loop true u)) = closedArc K r b)
    {k : ℝ≥0} (small : lipschitzExtensionConstant Space * k < 1)
    (bound : ∀ p q, dist (chartMark C s exchange spectators p - F p)
      (chartMark C s exchange spectators q - F q) ≤ k * dist (F p) (F q)) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x = x) ∧
      H 1 '' closedArc K a l = range (C.smoothingCircle s exchange) ∧
      H 1 '' closedArc K r b = range (C.smoothingCircle s (!exchange)) ∧
      (∀ e u, H 1 (F (.attachment e u)) = C.endCap s (Tangle.MarkedCrossingChart.face e) u) ∧
      ∀ j n, H 1 (F (.spectator j n)) = spectators j n := by
  obtain ⟨H,cf,ci,start,send⟩ := extend_marked_displacement F _ small bound
  refine ⟨H,cf,ci,start,?_,?_,fun e u => send (.attachment e u),fun j n => send (.spectator j n)⟩
  · rw [← early, ← range_comp]
    exact congrArg range (funext (fun u => send (.loop false u)))
  · rw [← late, ← range_comp]
    exact congrArg range (funext (fun u => send (.loop true u)))

end Trefoil.OneHole.Extraction
