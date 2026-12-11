import TrexagonCompat
import TrexagonDirectSampling
import TrexagonDirectSamplingSource

namespace Trefoil.DirectSampling
open Set Filter
open scoped Topology
noncomputable section

structure InversionSites (f : ℝ → Space) (b c : ℝ) where
  A : Station f 0
  C : Station f c
  B : Station f b
  D : Station f 1
  sourceAC : A.time < C.time
  sourceCB : C.time < B.time
  sourceBD : B.time < D.time
  span : D.time < A.time+1
  speedC : 0 < C.speed
  speedB : B.speed < 0
  innerB : 0 < b
  inversion : b < c
  innerC : c < 1

def HasChamberSamples (f : ℝ → Space) : Prop :=
  ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5 < t 0+1 ∧
    ∃ τ : ℝ, ChamberSigns τ (fun i => sourceRow (f (t i)))

private theorem get_samples {f : ℝ → Space} (S : Fin 6 → Sample f) {σ : ℝ}
    (h : ChamberSigns σ (fun i => (S i).limitRow))
    (order : ∀ i : Fin 5, (S i.castSucc).base < (S i.succ).base ∨
      (S i.castSucc).base = (S i.succ).base ∧ (S i.castSucc).shift < (S i.succ).shift)
    (span : (S 5).base < (S 0).base + 1) : HasChamberSamples f := by
  obtain ⟨e,he⟩ := (sample_source_signs S h order span).exists
  exact ⟨_, he⟩

theorem outerNegative_source {f : ℝ → Space} {b c h p : ℝ}
    (W : InversionSites f b c) (ap : W.A.time < p) (pc : p < W.C.time)
    (hy : f p 1 < 0) (hz : f p 2 = h*f p 1) (hbh : b < h) (hhc : h < c) : HasChamberSamples f := by
  have hpositive : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hmodel⟩ := (hpositive.and
    (outerNegative_signs W.innerB W.inversion W.innerC hbh hhc)).exists
  have ps : 0 < s := hs
  let n : ℝ := (-1)/(f p 1)
  have pn : 0 < n := div_pos_of_neg_of_neg (by norm_num) hy
  let F := fixedSample f p n pn
  have farrow : F.limitRow = star (-1) (-h) := by
    have sy : n*f p 1 = (-1) := by dsimp [n]; field_simp [hy.ne]
    have sz : n*f p 2 = (-h) := by rw [hz]; calc
                                      n*(h*f p 1) = (n*f p 1)*h := by ring
                                      _ = _ := by rw [sy]; ring
    change star (n*f p 1) (n*f p 2) = _
    rw [sy,sz]
  let S : Fin 6 → Sample f := ![W.A.sample 0, F, W.C.sample s, W.B.sample 0, W.B.sample (-1), W.D.sample (s^2)]
  have models : (fun i => (S i).limitRow) = outerNegative b c h s := by
    funext i
    fin_cases i <;> first | rfl | exact farrow
  apply get_samples S (σ := 1)
  · rw [models]; exact hmodel
  · intro i
    fin_cases i
    · exact Or.inl ap
    · exact Or.inl pc
    · exact Or.inl W.sourceCB
    · apply Or.inr
      refine ⟨rfl, ?_⟩
      change 0/W.B.speed < (-1)/W.B.speed
      exact by simpa using! div_pos_of_neg_of_neg (by norm_num) W.speedB
    · exact Or.inl W.sourceBD
  · exact W.span

theorem outerPositive_source {f : ℝ → Space} {b c h p : ℝ}
    (W : InversionSites f b c) (ap : W.A.time < p) (pc : p < W.C.time)
    (hy : 0 < f p 1) (hz : f p 2 = h*f p 1) (hbh : b < h) (hhc : h < c) : HasChamberSamples f := by
  have hpositive : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hmodel⟩ := (hpositive.and
    (outerPositive_signs W.innerB W.inversion W.innerC hbh hhc)).exists
  have ps : 0 < s := hs
  let n : ℝ := 1/(f p 1)
  have pn : 0 < n := div_pos one_pos hy
  let F := fixedSample f p n pn
  have farrow : F.limitRow = star 1 h := by
    have sy : n*f p 1 = 1 := by dsimp [n]; field_simp [hy.ne']
    have sz : n*f p 2 = h := by rw [hz]; calc
                                      n*(h*f p 1) = (n*f p 1)*h := by ring
                                      _ = _ := by rw [sy]; ring
    change star (n*f p 1) (n*f p 2) = _
    rw [sy,sz]
  let S : Fin 6 → Sample f := ![W.A.sample (s^2), F, W.C.sample (-s), W.C.sample 0, W.B.sample 1, W.D.sample 0]
  have models : (fun i => (S i).limitRow) = outerPositive b c h s := by
    funext i
    fin_cases i <;> first | rfl | exact farrow
  apply get_samples S (σ := 1)
  · rw [models]; exact hmodel
  · intro i
    fin_cases i
    · exact Or.inl ap
    · exact Or.inl pc
    · apply Or.inr
      refine ⟨rfl, ?_⟩
      change (-s)/W.C.speed < 0/W.C.speed
      exact by simpa using! div_neg_of_neg_of_pos (neg_lt_zero.mpr ps) W.speedC
    · exact Or.inl W.sourceCB
    · exact Or.inl W.sourceBD
  · exact W.span

theorem middleLow_source {f : ℝ → Space} {b c h p : ℝ}
    (W : InversionSites f b c) (cp : W.C.time < p) (pb : p < W.B.time)
    (hy : 0 < f p 1) (hz : f p 2 = h*f p 1) (hhb : h < b) : HasChamberSamples f := by
  have hpositive : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hmodel⟩ := (hpositive.and
    (middleLow_signs W.innerB W.inversion W.innerC hhb)).exists
  have ps : 0 < s := hs
  let n : ℝ := 1/(f p 1)
  have pn : 0 < n := div_pos one_pos hy
  let F := fixedSample f p n pn
  have farrow : F.limitRow = star 1 h := by
    have sy : n*f p 1 = 1 := by dsimp [n]; field_simp [hy.ne']
    have sz : n*f p 2 = h := by rw [hz]; calc
                                      n*(h*f p 1) = (n*f p 1)*h := by ring
                                      _ = _ := by rw [sy]; ring
    change star (n*f p 1) (n*f p 2) = _
    rw [sy,sz]
  let S : Fin 6 → Sample f := ![W.A.sample 0, W.C.sample (-1), W.C.sample 0, F, W.B.sample (-s), W.D.sample (-(s^2))]
  have models : (fun i => (S i).limitRow) = middleLow b c h s := by
    funext i
    fin_cases i <;> first | rfl | exact farrow
  apply get_samples S (σ := 1)
  · rw [models]; exact hmodel
  · intro i
    fin_cases i
    · exact Or.inl W.sourceAC
    · apply Or.inr
      refine ⟨rfl, ?_⟩
      change (-1)/W.C.speed < 0/W.C.speed
      exact by simpa using! div_neg_of_neg_of_pos (by norm_num) W.speedC
    · exact Or.inl cp
    · exact Or.inl pb
    · exact Or.inl W.sourceBD
  · exact W.span

theorem outerSector_source {f : ℝ → Space} {b c p : ℝ}
    (W : InversionSites f b c) (ap : W.A.time < p) (pc : p < W.C.time)
     (hp : 0 < f p 2-b*f p 1) (hq : 0 < f p 2-c*f p 1) : HasChamberSamples f := by
  have hpositive : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hmodel⟩ := (hpositive.and
    (outerSector_signs W.innerB W.inversion W.innerC hp hq)).exists
  have ps : 0 < s := hs
  let F := fixedSample f p 1 one_pos
  have farrow : F.limitRow = star (f p 1) (f p 2) := by
    change star (1*f p 1) (1*f p 2) = _
    rw [one_mul,one_mul]
  let S : Fin 6 → Sample f := ![W.A.sample (s^2), F, W.C.sample (-s), W.B.sample s, W.B.sample (-1), W.D.sample 0]
  have models : (fun i => (S i).limitRow) = outerSector b c (f p 1) (f p 2) s := by
    funext i
    fin_cases i <;> first | rfl | exact farrow
  apply get_samples S (σ := (-1))
  · rw [models]; exact hmodel
  · intro i
    fin_cases i
    · exact Or.inl ap
    · exact Or.inl pc
    · exact Or.inl W.sourceCB
    · apply Or.inr
      refine ⟨rfl, ?_⟩
      change s/W.B.speed < (-1)/W.B.speed
      exact (div_neg_of_pos_of_neg ps W.speedB).trans (div_pos_of_neg_of_neg (by norm_num) W.speedB)
    · exact Or.inl W.sourceBD
  · exact W.span

end
end Trefoil.DirectSampling
