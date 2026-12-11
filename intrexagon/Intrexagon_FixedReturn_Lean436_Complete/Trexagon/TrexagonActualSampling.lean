import TrexagonCompat
import TrexagonRankThreeReversal
import TrexagonDirectSampling
import TrexagonDirectSamplingTransfer
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Trefoil.RankThreeReversal
open Set Filter DirectSampling
open scoped Topology
noncomputable section

def row (X Y Z : ℝ → ℝ) (s : ℝ) : Row := ![1,X s,Y s,Z s]

private def zoom (k : ℝ) (p : Row) : Row := ![p 0,p 1,k*p 2,k*p 3]

private theorem zoom_det (k : ℝ) (a b c d : Row) :
    det4 (zoom k a) (zoom k b) (zoom k c) (zoom k d) = k^2*det4 a b c d := by
  simp [det4, longitudinal, transverse, zoom]
  ring

private theorem unzoom {k σ : ℝ} (P : Samples) (hk : k ≠ 0)
    (h : ChamberSigns σ (fun i => zoom k (P i))) : ChamberSigns σ P := by
  intro j
  have fac : signedMinor (fun i => zoom k (P i)) j = k^2 * signedMinor P j := by
    cases j <;> simp [signedMinor,zoom_det]
  have hj := h j
  rw [fac,mul_left_comm] at hj
  exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hk)).mp hj

private def Fits (X Y Z : ℝ → ℝ) (u d : ℝ) (P : Row) : Prop :=
  ∃ w : ℝ → ℝ, (∀ e > 0, 0 < w e) ∧ Tendsto
    (fun e j => w e * zoom e⁻¹ (row X Y Z (u+e*d)) j) (𝓝[>] 0) (𝓝 P)

private theorem nearFits {X Y Z : ℝ → ℝ} {u x v : ℝ} (k : ℝ)
    (cx : Continuous X) (mark : X u=x ∧ Y u=0 ∧ Z u=0)
    (nz : v ≠ 0) (dy : HasDerivAt Y v u) (dz : HasDerivAt Z (x*v) u) :
    Fits X Y Z u (k/v) (near x k) := by
  let p (e : ℝ) := u+e*(k/v)
  have dp : HasDerivAt p (k/v) 0 := by
    simpa [p] using! ((hasDerivAt_id (0:ℝ)).mul_const (k/v)).const_add u
  have compSlope (f : ℝ → ℝ) (l : ℝ) (hd : HasDerivAt f l u) (h0 : f u=0) :
      Tendsto (fun e : ℝ => e⁻¹ * f (p e)) (𝓝[>] 0) (𝓝 (l*(k/v))) := by
    have D := (show HasDerivAt f l (p 0) by simpa [p] using! hd).comp 0 dp
    simpa [Function.comp_def,p,h0] using! D.tendsto_slope_zero_right
  refine ⟨fun _ => 1, fun _ _ => one_pos, tendsto_pi_nhds.mpr ?_⟩
  intro j
  fin_cases j
  · simp [row,zoom,near]
  · have h := (cx.continuousAt.comp dp.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa [p,row,zoom,near,Function.comp_def,mark.1] using! h
  · have h := compSlope Y v dy mark.2.1
    have eq : v*(k/v)=k := by field_simp
    simpa [p,row,zoom,near,eq] using! h
  · have h := compSlope Z (x*v) dz mark.2.2
    have eq : (x*v)*(k/v)=x*k := by
      rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ k nz]
    simpa [p,row,zoom,near,eq] using! h

private theorem farFits (X Y Z : ℝ → ℝ) (u : ℝ) {k : ℝ} (kp : 0<k) :
    Fits X Y Z u 0 (DirectSampling.star (k*Y u) (k*Z u)) := by
  refine ⟨fun e => e*k, fun e he => mul_pos he kp, tendsto_pi_nhds.mpr ?_⟩
  have e0 := (tendsto_id (α:=ℝ) (x:=𝓝 (0:ℝ))).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  intro j
  fin_cases j
  · simpa [row,zoom,DirectSampling.star] using! e0.mul_const k
  · simpa [row,zoom,DirectSampling.star] using! (e0.mul_const k).mul_const (X u)
  · apply (tendsto_const_nhds (x:=k*Y u)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp [row,zoom,show e ≠ 0 from (show 0<e from he).ne',mul_left_comm,mul_assoc]
  · apply (tendsto_const_nhds (x:=k*Z u)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp [row,zoom,show e ≠ 0 from (show 0<e from he).ne',mul_left_comm,mul_assoc]

def HasSignedSamples (X Y Z : ℝ → ℝ) : Prop :=
  ∃ (t : Fin 6 → ℝ) (σ : ℝ), StrictMono t ∧ t 5 < t 0+1 ∧
    ChamberSigns σ (fun i => row X Y Z (t i))

private theorem realize {X Y Z : ℝ → ℝ} {P : Samples} {base shift : Fin 6 → ℝ} {σ : ℝ}
    (model : ChamberSigns σ P)
    (fit : ∀ i, Fits X Y Z (base i) (shift i) (P i))
    (ord : ∀ i : Fin 5, base i.castSucc < base i.succ ∨
      base i.castSucc = base i.succ ∧ shift i.castSucc < shift i.succ)
    (span : base 5 < base 0 + 1) : HasSignedSamples X Y Z := by
  choose w wp lim using fit
  let source (e : ℝ) (i : Fin 6) := row X Y Z (base i+e*shift i)
  let q (e : ℝ) (i : Fin 6) (j : Fin 4) := w i e * zoom e⁻¹ (source e i) j
  have signs := signs_of_tendsto (f:=q) (tendsto_pi_nhds.mpr lim) model
  obtain ⟨e,em,hq,ho,hs⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (signs.and (ordered_samples ord span))).exists
  have ep : 0<e := em
  have hz := (signs_row_scales (fun i => zoom e⁻¹ (source e i)) σ
    (fun i => w i e) (fun i => wp i e ep)).mp hq
  exact ⟨_,σ,ho,hs,unzoom (source e) (inv_ne_zero ep.ne') hz⟩

private theorem far_positive (X Y Z : ℝ → ℝ) {u : ℝ} (hp : 0 < Y u) :
    Fits X Y Z u 0 (DirectSampling.star 1 (Z u/Y u)) := by
  have h := farFits X Y Z u (inv_pos.mpr hp)
  simpa [hp.ne',div_eq_mul_inv,mul_comm] using! h

private theorem far_negative (X Y Z : ℝ → ℝ) {u : ℝ} (hn : Y u < 0) :
    Fits X Y Z u 0 (DirectSampling.star (-1) (-(Z u/Y u))) := by
  have h := farFits X Y Z u (neg_pos.mpr (inv_lt_zero.mpr hn))
  simpa [hn.ne,div_eq_mul_inv,mul_comm] using! h

theorem four_tests_of_no_signed_samples {X Y Z : ℝ → ℝ} {A C B D b c : ℝ}
    (m : SamplingMarks X Y Z A C B D b c) (cx : Continuous X)
    (no : ¬ HasSignedSamples X Y Z) : FourTests Y Z A C B b c := by
  obtain ⟨vA,nA,dYA,dZA⟩ := m.tanA
  obtain ⟨vC,pC,dYC,dZC⟩ := m.tanC
  obtain ⟨vB,nB,dYB,dZB⟩ := m.tanB
  obtain ⟨vD,nD,dYD,dZD⟩ := m.tanD
  have fitA (k : ℝ) := nearFits k cx m.atA nA dYA dZA
  have fitC (k : ℝ) := nearFits k cx m.atC pC.ne' dYC dZC
  have fitB (k : ℝ) := nearFits k cx m.atB nB.ne dYB dZB
  have fitD (k : ℝ) := nearFits k cx m.atD nD dYD dZD
  have posScale : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  constructor
  · intro u hu hy ⟨hb,hc⟩
    obtain ⟨s,hs,cert⟩ := (posScale.and (outerNegative_signs m.zero_b m.b_c m.c_one hb hc)).exists
    apply no
    let base : Fin 6 → ℝ := ![A, u, C, B, B, D]
    let shift : Fin 6 → ℝ := ![(0)/vA, 0, (s)/vC, (0)/vB, (-1)/vB, (s^2)/vD]
    apply realize (base:=base) (shift:=shift) cert
    · intro i
      fin_cases i
      · exact fitA (0)
      · exact far_negative X Y Z hy
      · exact fitC (s)
      · exact fitB (0)
      · exact fitB (-1)
      · exact fitD (s^2)
    · intro i
      fin_cases i
      · exact Or.inl hu.1
      · exact Or.inl hu.2
      · exact Or.inl m.cB
      · exact Or.inr ⟨rfl,div_lt_div_of_neg_of_lt nB (by linarith)⟩
      · exact Or.inl m.bD
    · exact m.span
  · intro u hu hy ⟨hb,hc⟩
    obtain ⟨s,hs,cert⟩ := (posScale.and (outerPositive_signs m.zero_b m.b_c m.c_one hb hc)).exists
    apply no
    let base : Fin 6 → ℝ := ![A, u, C, C, B, D]
    let shift : Fin 6 → ℝ := ![(s^2)/vA, 0, (-s)/vC, (0)/vC, (1)/vB, (0)/vD]
    apply realize (base:=base) (shift:=shift) cert
    · intro i
      fin_cases i
      · exact fitA (s^2)
      · exact far_positive X Y Z hy
      · exact fitC (-s)
      · exact fitC (0)
      · exact fitB (1)
      · exact fitD (0)
    · intro i
      fin_cases i
      · exact Or.inl hu.1
      · exact Or.inl hu.2
      · exact Or.inr ⟨rfl,(div_lt_div_iff_of_pos_right pC).mpr (by linarith)⟩
      · exact Or.inl m.cB
      · exact Or.inl m.bD
    · exact m.span
  · intro u hu hy hh
    obtain ⟨s,hs,cert⟩ := (posScale.and (middleLow_signs m.zero_b m.b_c m.c_one hh)).exists
    apply no
    let base : Fin 6 → ℝ := ![A, C, C, u, B, D]
    let shift : Fin 6 → ℝ := ![(0)/vA, (-1)/vC, (0)/vC, 0, (-s)/vB, (-(s^2))/vD]
    apply realize (base:=base) (shift:=shift) cert
    · intro i
      fin_cases i
      · exact fitA (0)
      · exact fitC (-1)
      · exact fitC (0)
      · exact far_positive X Y Z hy
      · exact fitB (-s)
      · exact fitD (-(s^2))
    · intro i
      fin_cases i
      · exact Or.inl m.aC
      · exact Or.inr ⟨rfl,(div_lt_div_iff_of_pos_right pC).mpr (by linarith)⟩
      · exact Or.inl hu.1
      · exact Or.inl hu.2
      · exact Or.inl m.bD
    · exact m.span
  · intro u hu ⟨hp,hq⟩
    obtain ⟨s,hs,cert⟩ := (posScale.and (outerSector_signs m.zero_b m.b_c m.c_one hp hq)).exists
    apply no
    let base : Fin 6 → ℝ := ![A, u, C, B, B, D]
    let shift : Fin 6 → ℝ := ![(s^2)/vA, 0, (-s)/vC, (s)/vB, (-1)/vB, (0)/vD]
    apply realize (base:=base) (shift:=shift) cert
    · intro i
      fin_cases i
      · exact fitA (s^2)
      · exact by simpa using! farFits X Y Z u (k:=1) one_pos
      · exact fitC (-s)
      · exact fitB (s)
      · exact fitB (-1)
      · exact fitD (0)
    · intro i
      fin_cases i
      · exact Or.inl hu.1
      · exact Or.inl hu.2
      · exact Or.inl m.cB
      · exact Or.inr ⟨rfl,div_lt_div_of_neg_of_lt nB (by linarith)⟩
      · exact Or.inl m.bD
    · exact m.span

end
end Trefoil.RankThreeReversal
