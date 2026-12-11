import TrexagonCompat
import TrexagonDirectSamplingCore
import Mathlib.Tactic.FinCases

namespace Trefoil.DirectSampling
open Filter Set
open scoped Topology
noncomputable section

theorem det4_row_scales (a b c d : Row) (u v w x : ℝ) :
    det4 (fun i => u*a i) (fun i => v*b i) (fun i => w*c i) (fun i => x*d i) =
      (u*v*w*x)*det4 a b c d := by
  simp only [det4, longitudinal, transverse]
  ring

private theorem minor_row_scales (P : Samples) (u : Fin 6 → ℝ)
    (hu : ∀ i, 0 < u i) (j : Minor) :
    ∃ k : ℝ, 0 < k ∧
      signedMinor (fun i z => u i * P i z) j = k * signedMinor P j := by
  cases j <;> simp only [signedMinor,det4_row_scales,mul_neg] <;>
    exact ⟨_, mul_pos (mul_pos (mul_pos (hu _) (hu _)) (hu _)) (hu _), rfl⟩

theorem signs_row_scales (P : Samples) (σ : ℝ) (u : Fin 6 → ℝ) (hu : ∀ i, 0 < u i) :
    ChamberSigns σ (fun i z => u i * P i z) ↔ ChamberSigns σ P := by
  constructor
  · intro h j
    obtain ⟨k,hk,eq⟩ := minor_row_scales P u hu j
    have hh := h j
    rw [eq, mul_left_comm] at hh
    exact (mul_pos_iff_of_pos_left hk).mp hh
  · intro h j
    obtain ⟨k,hk,eq⟩ := minor_row_scales P u hu j
    rw [eq, mul_left_comm]
    exact mul_pos hk (h j)

private theorem continuous_signedMinor (j : Minor) : Continuous (fun P : Samples => signedMinor P j) := by
  cases j <;> simp only [signedMinor, det4, longitudinal, transverse] <;> fun_prop

theorem signs_of_tendsto {α : Type*} {l : Filter α} {f : α → Samples} {P : Samples}
    {σ : ℝ} (hf : Tendsto f l (𝓝 P)) (h : ChamberSigns σ P) :
    ∀ᶠ t in l, ChamberSigns σ (f t) := by
  have each (j : Minor) : ∀ᶠ t in l, 0 < σ * signedMinor (f t) j := by
    have hc : Continuous (fun Q : Samples => σ * signedMinor Q j) :=
      continuous_const.mul (continuous_signedMinor j)
    exact (hc.continuousAt.tendsto.comp hf).eventually_const_lt (h j)
  filter_upwards [each .frame, each .early₁, each .early₂, each .early₃, each .early₄,
    each .late₁, each .late₂, each .late₃, each .late₄, each .cross, each .height]
    with s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  intro j
  cases j <;> assumption

theorem ordered_samples {base shift : Fin 6 → ℝ}
    (order : ∀ i : Fin 5, base i.castSucc < base i.succ ∨
      base i.castSucc = base i.succ ∧ shift i.castSucc < shift i.succ)
    (span : base 5 < base 0+1) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      StrictMono (fun i => base i + e*shift i) ∧
      base 5 + e*shift 5 < base 0 + e*shift 0 + 1 := by
  have each (i : Fin 5) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      base i.castSucc + e*shift i.castSucc < base i.succ + e*shift i.succ := by
    rcases order i with h | ⟨eq,lt⟩
    · have lhs : Continuous (fun e : ℝ => base i.castSucc + e*shift i.castSucc) := by fun_prop
      have rhs : Continuous (fun e : ℝ => base i.succ + e*shift i.succ) := by fun_prop
      exact (lhs.continuousAt.eventually_lt rhs.continuousAt
        (by simpa using! h)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      rw [eq]
      linarith only [mul_lt_mul_of_pos_left lt (show 0 < e from he)]
  have together := eventually_all.mpr each
  have low : Continuous (fun e : ℝ => base 5 + e*shift 5) := by fun_prop
  have high : Continuous (fun e : ℝ => base 0 + e*shift 0 + 1) := by fun_prop
  have ends : ∀ᶠ e in 𝓝[>] (0 : ℝ), base 5 + e*shift 5 < base 0 + e*shift 0 + 1 :=
    (low.continuousAt.eventually_lt high.continuousAt (by simpa using! span)).filter_mono nhdsWithin_le_nhds
  filter_upwards [together,ends] with e ho he
  exact ⟨Fin.strictMono_iff_lt_succ.mpr ho, he⟩

end
end Trefoil.DirectSampling
