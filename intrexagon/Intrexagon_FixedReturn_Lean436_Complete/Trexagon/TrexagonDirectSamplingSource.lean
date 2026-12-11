import TrexagonCompat
import TrexagonDirectSamplingCoordinates
import RulingSourceSamples

namespace Trefoil.DirectSampling
open Filter Set Nondevelopable
open scoped Topology
noncomputable section

def sourceRow (v : Space) : Row := ![1, v 0, v 1, v 2]

private theorem sourceRow_cont : Continuous sourceRow := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [sourceRow] <;> fun_prop

structure Station (f : ℝ → Space) (x : ℝ) where
  time : ℝ
  speed : ℝ
  velocity : Space
  hit : f time = !₂[x,0,0]
  derivative : HasDerivAt f velocity time
  nonzero : speed ≠ 0
  y_velocity : velocity 1 = speed
  z_velocity : velocity 2 = x*speed

structure Sample (f : ℝ → Space) where
  base : ℝ
  shift : ℝ
  scale : ℝ → ℝ
  limitRow : Row
  positive : ∀ e : ℝ, 0 < e → 0 < scale e
  limit : Tendsto (fun e : ℝ => fun j : Fin 4 =>
      scale e * sourceRow (rawZoom e (f (base + e*shift))) j)
    (𝓝[>] 0) (𝓝 limitRow)

def Station.sample {f : ℝ → Space} {x : ℝ} (S : Station f x) (q : ℝ) : Sample f where
  base := S.time
  shift := q/S.speed
  scale := fun _ => 1
  limitRow := near x q
  positive := fun _ _ => one_pos
  limit := by
    have h := raw_sample_limit f (step := q/S.speed) S.hit S.derivative
    have vy : q/S.speed*S.velocity 1 = q := by rw [S.y_velocity]; field_simp [S.nonzero]
    have vz : q/S.speed*S.velocity 2 = x*q := by rw [S.z_velocity]; field_simp [S.nonzero] <;> ring
    rw [vy,vz] at h
    have whole := (sourceRow_cont.tendsto _).comp h
    apply whole.congr'
    filter_upwards with e
    funext j
    simp only [Function.comp_apply, one_mul, mul_comm (q/S.speed) e]

def fixedSample (f : ℝ → Space) (t n : ℝ) (hn : 0 < n) : Sample f where
  base := t
  shift := 0
  scale := fun e => e*n
  limitRow := star (n*f t 1) (n*f t 2)
  positive := fun _ he => mul_pos he hn
  limit := by
    have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply tendsto_pi_nhds.mpr
    intro j
    have en := he.mul_const n
    have ex := en.mul_const (f t 0)
    fin_cases j
    · simpa [sourceRow,star,rawZoom] using! en
    · simpa [sourceRow,star,rawZoom] using! ex
    · apply (tendsto_const_nhds (x := n*f t 1)).congr'
      filter_upwards [self_mem_nhdsWithin] with e pos
      have ne := (show 0 < e from pos).ne'
      simp [sourceRow,star,rawZoom]
      field_simp [ne] <;> ring
    · apply (tendsto_const_nhds (x := n*f t 2)).congr'
      filter_upwards [self_mem_nhdsWithin] with e pos
      have ne := (show 0 < e from pos).ne'
      simp [sourceRow,star,rawZoom]
      field_simp [ne] <;> ring

def zoomMatrix (e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1,1,e⁻¹,e⁻¹]

private theorem zoom_coordinates (e : ℝ) (p : Space) :
    sourceRow (rawZoom e p) = inCoordinates (zoomMatrix e) (sourceRow p) := by
  funext j
  fin_cases j <;> simp [sourceRow,rawZoom,inCoordinates,zoomMatrix,
    Fin.sum_univ_four,Matrix.diagonal_apply,mul_comm]

theorem sample_source_signs {f : ℝ → Space} (S : Fin 6 → Sample f) {σ : ℝ}
    (h : ChamberSigns σ (fun i => (S i).limitRow))
    (order : ∀ i : Fin 5, (S i.castSucc).base < (S i.succ).base ∨
      (S i.castSucc).base = (S i.succ).base ∧ (S i.castSucc).shift < (S i.succ).shift)
    (span : (S 5).base < (S 0).base + 1) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), let t := fun i => (S i).base + e*(S i).shift
      StrictMono t ∧ t 5 < t 0+1 ∧
        ∃ τ : ℝ, ChamberSigns τ (fun i => sourceRow (f (t i))) := by
  have limits := tendsto_pi_nhds.mpr (fun i => (S i).limit)
  have signs := signs_of_tendsto limits h
  have ordered := ordered_samples (base := fun i => (S i).base)
    (shift := fun i => (S i).shift) order span
  filter_upwards [self_mem_nhdsWithin,signs,ordered] with e pos hg ho
  let t := fun i => (S i).base + e*(S i).shift
  let P : Samples := fun i => sourceRow (f (t i))
  have scales : ∀ i, 0 < (S i).scale e := fun i => (S i).positive e (show 0 < e from pos)
  have hz := (signs_row_scales (fun i => sourceRow (rawZoom e (f (t i)))) σ
    (fun i => (S i).scale e) scales).mp hg
  have transformed : ChamberSigns σ (fun i => inCoordinates (zoomMatrix e) (P i)) := by
    simpa only [zoom_coordinates, P] using! hz
  exact ⟨ho.1,ho.2,σ*(zoomMatrix e).det,(signs_inCoordinates _ _ _).mp transformed⟩

end
end Trefoil.DirectSampling
