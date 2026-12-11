import TrexagonCompat
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem localize_affine_collision {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {O obstacle fixed : Set X} (M : X)
    (extend : ∀ {R T : Set X}, IsCompact R → IsClosed T → Disjoint R T →
      ∃ (g : X → X) (C : ℝ≥0), LipschitzWith C g ∧
        (∀ x ∈ R, g x=x-M) ∧ (∀ x ∈ T, g x=0))
    (motion : ∀ {d : X → X} {k : ℝ≥0}, k<1 → LipschitzWith k d →
      ∃ J : X ≃ₜ X, ∀ x, J x=x+d x)
    (co : IsCompact O) (cc : IsClosed obstacle) (cf : IsClosed fixed)
    (free : Disjoint (O ∩ obstacle) fixed)
    (available : ∀ η > 0, ∃ e ∈ Ioo (0 : ℝ) η,
      Disjoint obstacle ((fun x => x+(-e) • (x-M)) '' O)) :
    ∃ J : X ≃ₜ X,
      (∀ x ∈ fixed, ∀ᶠ y in 𝓝 x, J y = y) ∧ Disjoint obstacle (J '' O) := by
  let coll := O ∩ obstacle
  have compactColl : IsCompact coll := co.inter_right cc
  obtain ⟨r,rp,clear⟩ := free.exists_cthickenings compactColl cf
  obtain ⟨g,C,lip,move,still⟩ := extend
    (show IsCompact (cthickening r coll) from compactColl.cthickening)
    (show IsClosed (cthickening r fixed) from isClosed_cthickening) clear
  let remnant := O ∩ (thickening r coll)ᶜ
  have cr : IsCompact remnant := co.inter_right isOpen_thickening.isClosed_compl
  let step (e : ℝ) (x : X) := x + (-e) • g x
  have cont : Continuous (fun q : ℝ × X => step q.1 q.2) :=
    continuous_snd.add (continuous_fst.neg.smul (lip.continuous.comp continuous_snd))
  have keep : ∀ᶠ e in 𝓝 (0:ℝ), ∀ x∈remnant, step e x ∈ obstacleᶜ := by
    apply cr.eventually_forall_of_forall_eventually
    intro x hx
    have away : x ∉ obstacle :=
      fun h => hx.2 (self_subset_thickening rp coll ⟨hx.1,h⟩)
    apply cont.continuousAt.eventually
    apply cc.isOpen_compl.mem_nhds
    simpa [step] using! away
  obtain ⟨δ,dp,small⟩ := Metric.eventually_nhds_iff.mp keep
  obtain ⟨e,he,affclear⟩ := available (min δ (1/((C:ℝ)+1))) (lt_min dp (by positivity))
  have ed := he.2.trans_le (min_le_left ..)
  have ub := he.2.trans_le (min_le_right ..)
  let k : ℝ≥0 := ⟨e,he.1.le⟩
  have contract : k*C<1 := by
    apply NNReal.coe_lt_coe.mp
    change e*(C:ℝ)<1
    have bound := (lt_div_iff₀ (show 0<(C:ℝ)+1 by positivity)).mp ub
    linarith [he.1]
  have lip' : LipschitzWith (k*C) (fun x => (-e) • g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg he.1.le]
    change e * ‖g x-g y‖ ≤ (e*(C:ℝ))*dist x y
    rw [←dist_eq_norm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) he.1.le
  obtain ⟨J,value⟩ := motion contract lip'
  have eqStep (x : X) : J x = step e x := value x
  refine ⟨J,?_,Set.disjoint_right.mpr ?_⟩
  · intro x hx
    filter_upwards [ball_mem_nhds x rp] with y hy
    have mem := thickening_subset_cthickening r fixed (ball_subset_thickening hx r hy)
    rw [eqStep]; simp [step,still y mem]
  · rintro _ ⟨x,hx,rfl⟩
    rw [eqStep]
    by_cases near : x ∈ thickening r coll
    · have aff : step e x = (fun x => x+(-e) • (x-M)) x := by
        simp [step,move x (thickening_subset_cthickening r coll near)]
      rw [aff]
      exact Set.disjoint_right.mp affclear (mem_image_of_mem _ hx)
    · exact small (by simpa [Real.dist_eq,abs_of_pos he.1] using! ed) x ⟨hx,near⟩

end
end Trefoil.OneHole.Extraction.DirectAligned
