import TrexagonCompat
import Trefoil.Ambient
import Trefoil.Interpolation

namespace Trefoil
open Set Filter Cone Interpolation
open scoped Topology NNReal

private theorem injective_displacement {d : Space → Space} {c : ℝ≥0}
    (hc : c < 1) (hd : LipschitzWith c d) : Function.Injective fun x => x + d x := by
  intro x y h
  by_contra ne
  have p := dist_pos.mpr ne
  have e : x-y = d y-d x := by
    change x + d x = y + d y at h
    calc
      x-y = (x+d x)-y-d x := by abel
      _ = _ := by rw [h]; abel
  have he : dist x y = dist (d x) (d y) := by rw [dist_eq_norm,e,←dist_eq_norm,dist_comm]
  have b := hd.dist_le_mul x y
  rw [←he] at b
  have c' : (c:ℝ) < 1 := hc
  nlinarith

theorem hexagon_stability_of_weights (V : Fin 6 → Space) (emb : Function.Injective (polygonMap V))
    (weights : ∀ a : Fin 6, ∃ (C : ℝ≥0) (w : Space → ℝ), LipschitzWith C w ∧
      ∀ (i : Fin 6) (s : Ico (0:ℝ) 1), w (polygonMap V (i,s)) =
        (1-s.val)*indicator a i+s.val*indicator a (i+1)) :
    ∀ᶠ w : Fin 6 → Space in 𝓝 V, Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap V)) (range (polygonMap w)) := by
  classical
  choose C u hu values using weights
  let cost (w : Fin 6 → Space) : ℝ≥0 := ∑ i, C i * ‖w i - V i‖₊
  have hc : Continuous cost := by dsimp [cost]; fun_prop
  have zero : cost V = 0 := by simp [cost]
  have small : ∀ᶠ w in 𝓝 V, cost w < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [zero])
  filter_upwards [small] with w hw
  let d (x : Space) : Space := ∑ i, u i x • (w i - V i)
  have hd : LipschitzWith (cost w) d := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,d,← Finset.sum_sub_distrib,← sub_smul]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i, ((C i : ℝ) * ‖x-y‖) * ‖w i - V i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [dist_eq_norm] using! (hu i).dist_le_mul x y
      _ = _ := by simp [cost,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  have endpoint (q : Fin 6 × Ico (0:ℝ) 1) :
      polygonMap V q + d (polygonMap V q) = polygonMap w q := by
    obtain ⟨i,s⟩ := q
    have select (k : Fin 6) : ∑ a, indicator a k • (w a-V a) = w k-V k := by
      simp [Interpolation.indicator,ite_smul]
    have de : d (polygonMap V (i,s)) =
        (1-s.val) • (w i - V i) + s.val • (w (i+1) - V (i+1)) := by
      simp only [d,values,add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum]
      exact congrArg₂ (· + ·) (congrArg _ (select i)) (congrArg _ (select (i+1)))
    rw [de]
    simp only [polygonMap,edge,smul_sub]
    abel
  have image_eq : (fun x => x + d x) '' range (polygonMap V) = range (polygonMap w) := by
    rw [←range_comp]
    exact congrArg range (funext endpoint)
  constructor
  · intro a b h
    apply emb
    apply injective_displacement hw hd
    exact (endpoint a).trans (h.trans (endpoint b).symm)
  · rw [← image_eq]
    exact small_displacement hw hd _

theorem hexagon_stability {v : Fin 6 → Point} (g : GeneralPosition v) :
    ∀ᶠ w : Fin 6 → Space in 𝓝 (toSpace ∘ v),
      Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap (toSpace ∘ v))) (range (polygonMap w)) :=
  hexagon_stability_of_weights _ g.embedded (vertex_weight g)

theorem source_of_template_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (K : AnalyticKnot) {v : Fin 6 → Point} (g : GeneralPosition v)
    (t : ι → Fin 6 → ℝ) (ordered : ∀ᶠ n in l, StrictMono (t n))
    (inTurn : ∀ᶠ n in l, ∀ i, t n i ∈ Ico 0 1)
    (converges : Tendsto (fun n => K.curve ∘ t n) l (𝓝 (toSpace ∘ v)))
    {m : Bool} (model : AmbientIsotopic (range (polygonMap (toSpace ∘ v))) (torusTrefoil m)) :
    HasTrefoilHexagon K := by
  obtain ⟨n,hn,ht,hemb,his⟩ := (ordered.and (inTurn.and (converges.eventually (hexagon_stability g)))).exists
  exact ⟨t n,hn,ht,hemb,m,his.symm.trans model⟩

end Trefoil
