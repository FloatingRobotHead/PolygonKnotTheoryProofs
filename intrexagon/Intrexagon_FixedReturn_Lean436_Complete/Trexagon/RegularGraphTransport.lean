import TrexagonCompat
import GraphEdgeVariation
import GraphMetricRegular
import BoundedGraphMotion

namespace Trefoil.GraphMetric
open Set Filter
open scoped Topology NNReal
noncomputable section

theorem c1_graph_transport {ι W : Type*} [Finite ι] [TopologicalSpace W]
    (f d : W → ι → ℝ → Space)
    (hf : ∀ i, Continuous (fun p : W×ℝ => f p.1 i p.2))
    (hd : ∀ i, Continuous (fun p : W×ℝ => d p.1 i p.2))
    (der : ∀ w i s, HasDerivAt (f w i) (d w i s) s)
    (z : W) (metric : EdgeMetric (fun i (s : Time) => f z i s))
    (matched : ∀ᶠ w in 𝓝 z, ∀ i j (s t : Time),
      f z i s=f z j t → f w i s=f w j t) :
    ∀ᶠ w in 𝓝 z, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ ∀ i (s : Time), H 1 (f z i s)=f w i s := by
  obtain ⟨δ,dp,construct⟩ := ambient_of_small_graph_perturbation _ metric
  let c : ℝ≥0 := ⟨δ,dp.le⟩
  have cp : 0<c := dp
  have near (i : ι) := c1_edge_variation (fun w => f w i) (fun w => d w i)
    (hf i) (hd i) (fun w s => der w i s) z cp
  filter_upwards [Filter.eventually_all.mpr near,matched] with w estimates glue
  apply construct (fun i s => f w i s) _ _ glue
  · intro i s
    simpa only [dist_eq_norm] using! ((estimates i).1 s s.property).le
  · intro i s t
    simpa only [Real.dist_eq] using!
      (estimates i).2.dist_le_mul (x:=s.val) s.property (y:=t.val) t.property

theorem bounded_c1_graph_transport {ι W : Type*} [Finite ι] [TopologicalSpace W]
    (f d : W → ι → ℝ → Space)
    (hf : ∀ i, Continuous (fun p : W×ℝ => f p.1 i p.2))
    (hd : ∀ i, Continuous (fun p : W×ℝ => d p.1 i p.2))
    (der : ∀ w i s, HasDerivAt (f w i) (d w i s) s)
    (z : W) (metric : EdgeMetric (fun i (s : Time) => f z i s))
    (matched : ∀ᶠ w in 𝓝 z, ∀ i j (s t : Time),
      f z i s=f z j t → f w i s=f w j t)
    {η : ℝ} (hp : 0<η) :
    ∀ᶠ w in 𝓝 z, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
      ∀ i (s : Time), H 1 (f z i s)=f w i s := by
  obtain ⟨ε,ep,δ,dp,construct⟩ := Handcuff.bounded_graph_displacement_motion
    (fun p : ι×Time => f z p.1 p.2) hp
  obtain ⟨v,vp,bound⟩ := graph_displacement_bound _ metric ep
  let c : ℝ≥0 := ⟨min δ v,(lt_min dp vp).le⟩
  have cp : 0<c := lt_min dp vp
  have near (i : ι) := c1_edge_variation (fun w => f w i) (fun w => d w i)
    (hf i) (hd i) (fun w s => der w i s) z cp
  filter_upwards [Filter.eventually_all.mpr near,matched] with w estimates glue
  have unif (i) (s : Time) : ‖f w i s-f z i s‖≤(c:ℝ) := by
    simpa only [dist_eq_norm] using! ((estimates i).1 s s.property).le
  have along (i) (s t : Time) :
      dist (f w i s-f z i s) (f w i t-f z i t) ≤ (c:ℝ)*|(s:ℝ)-t| := by
    simpa only [Real.dist_eq] using! (estimates i).2.dist_le_mul (x:=s.val) s.property (y:=t.val) t.property
  have control := bound (fun i s => f w i s)
    (fun i s => (unif i s).trans (min_le_right ..))
    (fun i s t => (along i s t).trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) (abs_nonneg _))) glue
  obtain ⟨H,forward,backward,start,small,move⟩ := construct
    (fun p => f w p.1 p.2) (fun p q => control p.1 q.1 p.2 q.2)
    (fun p => (unif p.1 p.2).trans (min_le_left ..))
  exact ⟨H,forward,backward,start,small,fun i s => move (i,s)⟩

theorem regular_graph_transport {ι W : Type*} [Finite ι] [TopologicalSpace W]
    (f d : W → ι → ℝ → Space)
    (hf : ∀ i, Continuous (fun p : W×ℝ => f p.1 i p.2))
    (hd : ∀ i, Continuous (fun p : W×ℝ => d p.1 i p.2))
    (der : ∀ w i s, HasDerivAt (f w i) (d w i s) s)
    (z : W)
    (strict : ∀ i (s : Time), HasStrictDerivAt (f z i) (d z i s) s)
    (regular : ∀ i (s : Time), d z i s≠0)
    (embedded : ∀ i, Function.Injective (fun s : Time => f z i s))
    (transverse : ∀ i j, i≠j → ∀ s t : Time, f z i s=f z j t →
      LinearIndependent ℝ ![d z i s,d z j t])
    (matched : ∀ᶠ w in 𝓝 z, ∀ i j (s t : Time),
      f z i s=f z j t → f w i s=f w j t)
    {η : ℝ} (hp : 0<η) :
    ∀ᶠ w in 𝓝 z, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
      ∀ i (s : Time), H 1 (f z i s)=f w i s :=
  bounded_c1_graph_transport f d hf hd der z
    (edgeMetric_of_regular_linearlyIndependent (f z) (fun i s => d z i s)
      strict regular embedded transverse) matched hp

end
end Trefoil.GraphMetric
