import TrexagonCompat
import Trefoil.Jets

namespace Trefoil
open Set Filter Cone
open scoped Topology

noncomputable def jetCoefficient {f : ℝ → ℝ} {p : ℝ} (af : AnalyticAt ℝ f p)
    {n : ℕ} (ord : af.order = n) : ℝ := (scaled_analytic_jet af ord).choose

private noncomputable def zoom (r : ℝ) : Magnification where
  scale := fun i => if 0 < r then (![1, (r^3)⁻¹, (r^6)⁻¹] : Fin 3 → ℝ) i else 1
  positive := by intro i; split_ifs <;> fin_cases i <;> simp <;> positivity
  offset := 0
  shear := 0

theorem AnalyticKnot.coordAt (K : AnalyticKnot) (i : Fin 3) (p : ℝ) :
    AnalyticAt ℝ (fun s => K.curve s i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).analyticAt _ |>.comp (K.analytic p (mem_univ _))

noncomputable def jetVertex (K : AnalyticKnot) (p a : ℝ) (q n k : ℕ)
    (hy : (K.coordAt 1 p).order = n) (hz : (K.coordAt 2 p).order = k) : Point :=
  (K.curve p 0,
   if 3=q*n then a^n * jetCoefficient _ hy else 0,
   if 6=q*k then a^k * jetCoefficient _ hz else 0)

private theorem vertex_limit (K : AnalyticKnot) (p a : ℝ) (q n k : ℕ)
    (hq : 0<q) (qy : 3≤q*n) (qz : 6≤q*k)
    (hy : (K.coordAt 1 p).order = n) (hz : (K.coordAt 2 p).order = k) :
    Tendsto (fun r : ℝ => (zoom r).map (K.curve (p+r^q*a))) (𝓝[>] 0)
      (𝓝 (toSpace (jetVertex K p a q n k hy hz))) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ts : Tendsto (fun r : ℝ => p+r^q*a) (𝓝[>] 0) (𝓝 p) := by
    simpa [zero_pow hq.ne'] using! (tendsto_const_nhds (x := p)).add ((hr.pow q).mul_const a)
  have X := (K.coordAt 0 p).continuousAt.tendsto.comp ts
  have Y := (scaled_analytic_jet _ hy).choose_spec.2 q 3 a hq qy
  have Z := (scaled_analytic_jet _ hz).choose_spec.2 q 6 a hq qz
  apply ((PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.tendsto).comp
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · apply Tendsto.congr' _ X
    filter_upwards [self_mem_nhdsWithin] with r h
    simp [zoom,Magnification.map,show 0<r from h,Function.comp_def]
  · apply Tendsto.congr' _ Y
    filter_upwards [self_mem_nhdsWithin] with r h
    simp [zoom,Magnification.map,show 0<r from h,div_eq_mul_inv,mul_comm]
  · apply Tendsto.congr' _ Z
    filter_upwards [self_mem_nhdsWithin] with r h
    simp [zoom,Magnification.map,show 0<r from h,div_eq_mul_inv,mul_comm]

theorem source_of_ordered_jets (K : AnalyticKnot) (p a : Fin 6 → ℝ) (q n k : Fin 6 → ℕ)
    (inside : ∀ i, p i ∈ Ioo 0 1) (positive : ∀ i, 0 < q i)
    (order : ∀ i j, i<j → p i < p j ∨ p i = p j ∧ q i = q j ∧ a i < a j)
    (qy : ∀ i, 3≤q i*n i) (qz : ∀ i, 6≤q i*k i)
    (hy : ∀ i, (K.coordAt 1 (p i)).order = n i) (hz : ∀ i, (K.coordAt 2 (p i)).order = k i)
    (g : GeneralPosition (fun i => jetVertex K (p i) (a i) (q i) (n i) (k i) (hy i) (hz i)))
    {m : Bool} (model : AmbientIsotopic (range (polygonMap (fun i =>
      toSpace (jetVertex K (p i) (a i) (q i) (n i) (k i) (hy i) (hz i))))) (torusTrefoil m)) :
    HasTrefoilHexagon K := by
  have h := ordered_jet_times p a q inside positive order
  apply source_of_magnified_limit K g (fun r i => p i+r^(q i)*a i) zoom (h.mono fun _ e => e.1) (h.mono fun _ e => e.2) _ model
  exact tendsto_pi_nhds.mpr (fun i => vertex_limit K _ _ _ _ _ (positive i) (qy i) (qz i) _ _)

end Trefoil
