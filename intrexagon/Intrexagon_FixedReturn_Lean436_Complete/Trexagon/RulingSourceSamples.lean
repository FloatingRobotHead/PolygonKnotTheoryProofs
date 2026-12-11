import TrexagonCompat
import Trefoil.Statement

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

def rawZoom (r : ℝ) (x : Space) : Space := !₂[x 0,r⁻¹*x 1,r⁻¹*x 2]

theorem raw_sample_limit (f : ℝ → Space) {p step x : ℝ} {v : Space}
    (pos : f p = !₂[x,0,0]) (der : HasDerivAt f v p) :
    Tendsto (fun r : ℝ => rawZoom r (f (p+step*r))) (𝓝[>] 0)
      (𝓝 (!₂[x,step*(v 1),step*(v 2)] : Space)) := by
  let g (r : ℝ) := f (p+step*r)
  have shift : HasDerivAt (fun r : ℝ => p+step*r) step 0 := by
    simpa using! ((hasDerivAt_id (0:ℝ)).const_mul step).const_add p
  have deriv : HasDerivAt g (step • v) 0 := by
    apply HasDerivAt.scomp 0 _ shift
    simpa using! der
  have g0 : g 0 = !₂[x,0,0] := by simpa [g] using! pos
  have slopes := deriv.tendsto_slope_zero_right
  have values := deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  apply ((PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.tendsto).comp
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.tendsto _).comp values
    rw [g0] at h
    exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr; simp [g,rawZoom])
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.tendsto _).comp slopes
    rw [g0] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [Function.comp_def,g,rawZoom,show 0<r from hr,PiLp.smul_apply,PiLp.sub_apply]
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.tendsto _).comp slopes
    rw [g0] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [Function.comp_def,g,rawZoom,show 0<r from hr,PiLp.smul_apply,PiLp.sub_apply]

def sampleTimes (a c b d wc wb wd r : ℝ) : Fin 6 → ℝ :=
  ![a,c-wc*r,c+wc*r,b-wb*r,b+wb*r,d+wd*r]

theorem sampleTimes_order {a c b d wc wb wd : ℝ} (ac : a<c) (cb : c<b) (bd : b<d)
    (span : d<a+1) (hc : 0<wc) (hb : 0<wb) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), StrictMono (sampleTimes a c b d wc wb wd r) ∧
      sampleTimes a c b d wc wb wd r 5 < sampleTimes a c b d wc wb wd r 0+1 := by
  have near {u v : ℝ → ℝ} (cu : Continuous u) (cv : Continuous v) (h : u 0<v 0) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), u r<v r :=
    (cu.continuousAt.eventually_lt cv.continuousAt h).filter_mono nhdsWithin_le_nhds
  have h1 := near (u:=fun _ => a) (v:=fun r => c-wc*r) (by fun_prop) (by fun_prop) (by simpa using! ac)
  have h2 := near (u:=fun r => c+wc*r) (v:=fun r => b-wb*r) (by fun_prop) (by fun_prop) (by simpa using! cb)
  have h3 := near (u:=fun r => b+wb*r) (v:=fun r => d+wd*r) (by fun_prop) (by fun_prop) (by simpa using! bd)
  have h4 := near (u:=fun r => d+wd*r) (v:=fun _ => a+1) (by fun_prop) (by fun_prop) (by simpa using! span)
  filter_upwards [self_mem_nhdsWithin,h1,h2,h3,h4] with r hr e1 e2 e3 e4
  have cpos := mul_pos hc (show 0<r from hr)
  have bpos := mul_pos hb (show 0<r from hr)
  refine ⟨Fin.strictMono_iff_lt_succ.mpr (fun i => ?_),e4⟩
  fin_cases i <;> dsimp [sampleTimes] <;> linarith

end
end Trefoil.Nondevelopable
