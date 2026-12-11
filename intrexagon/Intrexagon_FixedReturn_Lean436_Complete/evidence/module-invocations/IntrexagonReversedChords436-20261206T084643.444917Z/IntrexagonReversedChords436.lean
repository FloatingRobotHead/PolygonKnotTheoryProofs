import TrexagonDirectSamplingEndpoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two reversed chords

In affine coordinates with return on the X-axis, the earlier chord is farther
along the return than the later chord. Nine chamber determinants are strictly
positive at this configuration. The only two zero determinants become positive
when the upper endpoint of the earlier chord moves to positive Z and the lower
endpoint of the later chord moves to negative Y. Those moves can be selected
independently and simultaneously. All six resulting vertices remain on the
original curve in their original cyclic order.
-/

namespace Intrexagon.ReversedChords

open Set Filter Trefoil Trefoil.DirectSampling
open scoped Topology
noncomputable section

/-- The six vertices before moving the two transverse endpoints. -/
def baseVertices (b c d α₋ α₊ β₋ β₊ : ℝ) : Fin 6 → Space :=
  ![!₂[0,0,0], !₂[c,-α₋,0], !₂[c,α₊,0], !₂[b,0,-β₋], !₂[b,0,β₊], !₂[d,0,0]]

/-- The same list with only `C₊` and `B₋` varying. -/
def movingVertices (b c d α₋ β₊ : ℝ) (p : Space × Space) : Fin 6 → Space :=
  ![!₂[0,0,0], !₂[c,-α₋,0], p.1, p.2, !₂[b,0,β₊], !₂[d,0,0]]

private def baseMinor (b c d α₋ α₊ β₋ β₊ : ℝ) : Minor → ℝ
  | .frame => α₋ * β₊ * d
  | .early₁ => α₊ * β₊ * d
  | .early₂ => 0
  | .early₃ => (α₋+α₊) * β₊ * c
  | .early₄ => (α₋+α₊) * β₊ * (d-c)
  | .late₁ => 0
  | .late₂ => α₋ * β₋ * d
  | .late₃ => α₋ * b * (β₋+β₊)
  | .late₄ => α₋ * (d-b) * (β₋+β₊)
  | .cross => α₊ * β₋ * d
  | .height => (c-b) * (α₋+α₊) * (β₋+β₊)

private theorem base_minor (b c d α₋ α₊ β₋ β₊ : ℝ) (j : Minor) :
    signedMinor (homogeneous (baseVertices b c d α₋ α₊ β₋ β₊)) j =
      baseMinor b c d α₋ α₊ β₋ β₊ j := by
  cases j <;>
    simp [signedMinor, homogeneous, affineRow, baseVertices, baseMinor,
      det4, longitudinal, transverse] <;> ring

private theorem nine_base_minors_positive {b c d α₋ α₊ β₋ β₊ : ℝ}
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < α₋) (hap : 0 < α₊) (hbm : 0 < β₋) (hbp : 0 < β₊)
    {j : Minor} (h₁ : j ≠ .early₂) (h₂ : j ≠ .late₁) :
    0 < signedMinor (homogeneous (baseVertices b c d α₋ α₊ β₋ β₊)) j := by
  rw [base_minor]
  have hc : 0 < c := hb.trans hbc
  have hd : 0 < d := hc.trans hcd
  have hdc : 0 < d-c := sub_pos.mpr hcd
  have hdb : 0 < d-b := sub_pos.mpr (hbc.trans hcd)
  have hcb : 0 < c-b := sub_pos.mpr hbc
  cases j <;> simp_all only [baseMinor, ne_eq, not_true_eq_false] <;> positivity

private theorem moving_minor_continuous (b c d α₋ β₊ : ℝ) (j : Minor) :
    Continuous (fun p : Space × Space =>
      signedMinor (homogeneous (movingVertices b c d α₋ β₊ p)) j) := by
  cases j <;>
    simp only [signedMinor, homogeneous, affineRow, movingVertices, det4,
      longitudinal, transverse, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const] <;> fun_prop

/-- The two determinants that vanish in the unmoved configuration depend only
on the intended transverse sides, even when the other coordinates move. -/
theorem opening_minors (b c d α₋ β₊ : ℝ) (C B : Space) :
    signedMinor (homogeneous (movingVertices b c d α₋ β₊ (C,B))) .early₂ =
      α₋ * d * C 2 ∧
    signedMinor (homogeneous (movingVertices b c d α₋ β₊ (C,B))) .late₁ =
      -(β₊ * d * B 1) := by
  constructor <;>
    simp [signedMinor, homogeneous, affineRow, movingVertices, det4,
      longitudinal, transverse] <;> ring

/-- Near the crossed-chord configuration, choosing the two indicated sides
opens all three strict piercings at once. -/
theorem chamberSigns_near_reversed_chords {b c d α₋ α₊ β₋ β₊ : ℝ}
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < α₋) (hap : 0 < α₊) (hbm : 0 < β₋) (hbp : 0 < β₊) :
    ∀ᶠ p : Space × Space in 𝓝 (!₂[c,α₊,0], !₂[b,0,-β₋]),
      0 < p.1 2 → p.2 1 < 0 →
      ChamberSigns 1 (homogeneous (movingVertices b c d α₋ β₊ p)) := by
  have each (j : Minor) : ∀ᶠ p : Space × Space in 𝓝 (!₂[c,α₊,0], !₂[b,0,-β₋]),
      j ≠ .early₂ → j ≠ .late₁ →
      0 < signedMinor (homogeneous (movingVertices b c d α₋ β₊ p)) j := by
    by_cases h₁ : j = .early₂
    · simp [h₁]
    by_cases h₂ : j = .late₁
    · simp [h₂]
    have hp := nine_base_minors_positive hb hbc hcd ham hap hbm hbp h₁ h₂
    exact ((moving_minor_continuous b c d α₋ β₊ j).continuousAt.eventually_const_lt hp).mono
      (fun _ h _ _ => h)
  filter_upwards [each .frame, each .early₁, each .early₃, each .early₄,
    each .late₂, each .late₃, each .late₄, each .cross, each .height]
    with p h0 h1 h3 h4 h6 h7 h8 h9 h10
  intro cp bn j
  have hd : 0 < d := hb.trans (hbc.trans hcd)
  have ho := opening_minors b c d α₋ β₊ p.1 p.2
  change 0 < 1 * signedMinor (homogeneous (movingVertices b c d α₋ β₊ p)) j
  rw [one_mul]
  cases j
  · exact h0 (by decide) (by decide)
  · exact h1 (by decide) (by decide)
  · rw [ho.1]; exact mul_pos (mul_pos ham hd) cp
  · exact h3 (by decide) (by decide)
  · exact h4 (by decide) (by decide)
  · rw [ho.2]; exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hbp hd) bn)
  · exact h6 (by decide) (by decide)
  · exact h7 (by decide) (by decide)
  · exact h8 (by decide) (by decide)
  · exact h9 (by decide) (by decide)
  · exact h10 (by decide) (by decide)

/-- A transverse scalar function takes positive values arbitrarily nearby. -/
theorem frequently_pos_of_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hz : f x = 0) (hn : deriv f x ≠ 0) : ∃ᶠ y in 𝓝 x, 0 < f y := by
  by_contra h
  have hh : ∀ᶠ y in 𝓝 x, f y ≤ f x := by
    filter_upwards [not_frequently.mp h] with y hy
    rw [hz]
    exact le_of_not_gt hy
  exact hn (show IsLocalMax f x from hh).deriv_eq_zero

/-- A transverse scalar function takes negative values arbitrarily nearby. -/
theorem frequently_neg_of_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hz : f x = 0) (hn : deriv f x ≠ 0) : ∃ᶠ y in 𝓝 x, f y < 0 := by
  by_contra h
  have hh : ∀ᶠ y in 𝓝 x, f x ≤ f y := by
    filter_upwards [not_frequently.mp h] with y hy
    rw [hz]
    exact le_of_not_gt hy
  exact hn (show IsLocalMin f x from hh).deriv_eq_zero

/-- An affine-normalized original curve with two reversed transverse chords
has six chamber samples, in the original source order. Only two endpoints
are moved, and the moves may be arbitrarily small. -/
theorem chamberSamples_of_normalized_reversed_chords
    {f : ℝ → Space} (hf : Continuous f)
    {a cm cp bm bp dₛ b c d α₋ α₊ β₋ β₊ : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hA : f a = !₂[0,0,0]) (hCm : f cm = !₂[c,-α₋,0])
    (hCp : f cp = !₂[c,α₊,0]) (hBm : f bm = !₂[b,0,-β₋])
    (hBp : f bp = !₂[b,0,β₊]) (hD : f dₛ = !₂[d,0,0])
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < α₋) (hap : 0 < α₊) (hbm : 0 < β₋) (hbp : 0 < β₊)
    (transC : deriv (fun s => f s 2) cp ≠ 0)
    (transB : deriv (fun s => f s 1) bm ≠ 0) : HasChamberSamples f := by
  have signC := frequently_pos_of_deriv_ne_zero (by rw [hCp]; rfl) transC
  have signB := frequently_neg_of_deriv_ne_zero (by rw [hBm]; rfl) transB
  have signs : ∃ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), 0 < f p.1 2 ∧ f p.2 1 < 0 := by
    rw [nhds_prod_eq]
    exact frequently_prod_and.mpr ⟨signC,signB⟩
  have pair_cont : Continuous (fun p : ℝ × ℝ => (f p.1, f p.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have near := pair_cont.continuousAt.eventually
    (chamberSigns_near_reversed_chords hb hbc hcd ham hap hbm hbp)
  have near' : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), 0 < f p.1 2 → f p.2 1 < 0 →
      ChamberSigns 1 (homogeneous (movingVertices b c d α₋ β₊ (f p.1,f p.2))) := by
    simpa only [hCp,hBm] using near
  have order : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), cm < p.1 ∧ p.1 < p.2 ∧ p.2 < bp := by
    have first : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), cm < p.1 :=
      continuousAt_fst.eventually_const_lt horder.2.1
    have second : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), p.1 < p.2 :=
      continuousAt_fst.eventually_lt continuousAt_snd horder.2.2.1
    have third : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), p.2 < bp :=
      continuousAt_snd.eventually_lt_const horder.2.2.2.1
    exact first.and (second.and third)
  obtain ⟨p,hsg,hnear,hord⟩ := (signs.and_eventually (near'.and order)).exists
  let t : Fin 6 → ℝ := ![a,cm,p.1,p.2,bp,dₛ]
  refine ⟨t,?_,hspan,1,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact horder.1
    · exact hord.1
    · exact hord.2.1
    · exact hord.2.2
    · exact horder.2.2.2.2
  · have vertices : (fun i => f (t i)) = movingVertices b c d α₋ β₊ (f p.1,f p.2) := by
      funext i
      fin_cases i <;> simp [t,movingVertices,hA,hCm,hBp,hD]
    have ss := hnear hsg.1 hsg.2
    simpa only [homogeneous, affineRow, ← vertices, sourceRow] using ss

/-- The normalized two-reversed-chords lemma, with the conclusion expressed as
an embedded original-vertex hexagon ambient isotopic to a trefoil. -/
theorem hexagon_of_normalized_reversed_chords
    (K : AnalyticKnot)
    {a cm cp bm bp dₛ b c d α₋ α₊ β₋ β₊ : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hA : K.curve a = !₂[0,0,0]) (hCm : K.curve cm = !₂[c,-α₋,0])
    (hCp : K.curve cp = !₂[c,α₊,0]) (hBm : K.curve bm = !₂[b,0,-β₋])
    (hBp : K.curve bp = !₂[b,0,β₊]) (hD : K.curve dₛ = !₂[d,0,0])
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < α₋) (hap : 0 < α₊) (hbm : 0 < β₋) (hbp : 0 < β₊)
    (transC : deriv (fun s => K.curve s 2) cp ≠ 0)
    (transB : deriv (fun s => K.curve s 1) bm ≠ 0) : HasTrefoilHexagon K := by
  apply hasHexagon_of_chamberSamples K
  exact chamberSamples_of_normalized_reversed_chords K.continuous horder hspan
    hA hCm hCp hBm hBp hD hb hbc hcd ham hap hbm hbp transC transB

end
end Intrexagon.ReversedChords
