import TrexagonCompat
import Trefoil.Statement

namespace Trefoil.GraphMetric
open Set

def EdgeMetric {ι : Type*} (f : ι → Time → Space) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ i j (s t : Time),
    (i=j ∧ |(s:ℝ)-t| ≤ C*dist (f i s) (f j t)) ∨
    (∃ u v : Time, f i u=f j v ∧
      |(s:ℝ)-u|+|(t:ℝ)-v| ≤ C*dist (f i s) (f j t)) ∨
    1 ≤ C*dist (f i s) (f j t)

theorem graph_displacement_bound {ι : Type*} (f : ι → Time → Space)
    (metric : EdgeMetric f) {ε : ℝ} (ep : 0<ε) :
    ∃ δ>0, ∀ g : ι → Time → Space,
      (∀ i s, ‖g i s-f i s‖ ≤ δ) →
      (∀ i (s t : Time), dist (g i s-f i s) (g i t-f i t) ≤ δ*|(s:ℝ)-t|) →
      (∀ i j s t, f i s=f j t → g i s=g j t) →
      ∀ i j s t,
        dist (g i s-f i s) (g j t-f j t) ≤ ε*dist (f i s) (f j t) := by
  obtain ⟨C,cp,metric⟩ := metric
  let δ := ε/(2*C)
  have dp : 0<δ := div_pos ep (mul_pos (by norm_num) cp)
  have dc : δ*C=ε/2 := by dsimp [δ]; field_simp <;> ring
  have half (d : ℝ) (hd : 0≤d) : δ*(C*d)≤ε*d := by
    rw [←mul_assoc,dc]
    exact mul_le_mul_of_nonneg_right (by linarith) hd
  refine ⟨δ,dp,?_⟩
  intro g unif lip glue i j s t
  rcases metric i j s t with ⟨rfl,same⟩|joined|far
  · exact (lip i s t).trans ((mul_le_mul_of_nonneg_left same dp.le).trans
      (half _ dist_nonneg))
  · obtain ⟨u,v,eq,near⟩ := joined
    have deq : g i u-f i u=g j v-f j v := by rw [glue i j u v eq,eq]
    calc
      dist (g i s-f i s) (g j t-f j t)
        ≤ dist (g i s-f i s) (g i u-f i u)+
          dist (g i u-f i u) (g j t-f j t) := dist_triangle ..
      _ ≤ δ*|(s:ℝ)-u|+δ*|(t:ℝ)-v| := by
        rw [deq,dist_comm (g j v-f j v)]
        exact add_le_add (by simpa only [deq] using! lip i s u) (lip j t v)
      _ = δ*(|(s:ℝ)-u|+|(t:ℝ)-v|) := by ring
      _ ≤ δ*(C*dist (f i s) (f j t)) := mul_le_mul_of_nonneg_left near dp.le
      _ ≤ _ := half _ dist_nonneg
  · calc
      dist (g i s-f i s) (g j t-f j t)
        ≤ ‖g i s-f i s‖+‖g j t-f j t‖ := by simpa only [dist_eq_norm] using! norm_sub_le (g i s-f i s) (g j t-f j t)
      _ ≤ 2*δ := by linarith [unif i s,unif j t]
      _ ≤ (2*δ)*(C*dist (f i s) (f j t)) :=
        le_mul_of_one_le_right (by positivity) far
      _ = ε*dist (f i s) (f j t) := by rw [←mul_assoc,show 2*δ*C=ε by nlinarith [dc]]

end Trefoil.GraphMetric
