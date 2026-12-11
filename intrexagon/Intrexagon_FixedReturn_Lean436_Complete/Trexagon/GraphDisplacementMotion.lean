import TrexagonCompat
import GraphDisplacementGlue
import GraphMotionExtension

namespace Trefoil.GraphMetric

theorem ambient_of_small_graph_perturbation {ι : Type*} [Finite ι]
    (f : ι → Time → Space) (metric : EdgeMetric f) :
    ∃ δ>0, ∀ g : ι → Time → Space,
      (∀ i s, ‖g i s-f i s‖ ≤ δ) →
      (∀ i (s t : Time), dist (g i s-f i s) (g i t-f i t) ≤ δ*|(s:ℝ)-t|) →
      (∀ i j s t, f i s=f j t → g i s=g j t) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ ∀ i s, H 1 (f i s)=g i s := by
  obtain ⟨ε,positive,extend⟩ := Handcuff.small_graph_displacement
    (fun p : ι × Time => f p.1 p.2)
  obtain ⟨δ,dp,bound⟩ := graph_displacement_bound f metric positive
  refine ⟨δ,dp,?_⟩
  intro g unif lip glue
  obtain ⟨H,forward,backward,start,finish⟩ := extend (fun p => g p.1 p.2)
    (fun p q => bound g unif lip glue p.1 q.1 p.2 q.2)
  exact ⟨H,forward,backward,start,fun i s => finish (i,s)⟩

end Trefoil.GraphMetric
