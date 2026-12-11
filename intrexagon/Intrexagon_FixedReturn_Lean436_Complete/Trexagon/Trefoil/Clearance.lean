import TrexagonCompat
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

namespace Trefoil
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radial (S : Set E) : Set E :=
  (fun z : ℝ × E => z.1 • z.2) '' (Icc 0 1 ×ˢ S)

def axisPart (d : E) (a b : ℝ) : Set E := (fun x : ℝ => x • d) '' Icc a b

def leftLoop (f : ℝ → E) (d : E) (cut p : ℝ) : Set E :=
  (f '' Icc 0 cut) ∪ axisPart d 0 p

def rightLoop (f : ℝ → E) (d : E) (cut p : ℝ) : Set E :=
  (f '' Icc cut 1) ∪ axisPart d p 1

def Aligned (f : ℝ → E) (d : E) : Prop := ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
  f u = x • d → f v = y • d → x < y → u < v

theorem radial_compact {S : Set E} (hS : IsCompact S) : IsCompact (radial S) :=
  (isCompact_Icc.prod hS).image (continuous_fst.smul continuous_snd)

theorem axisPart_compact (d : E) (a b : ℝ) : IsCompact (axisPart d a b) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

theorem leftLoop_compact {f : ℝ → E} (hf : Continuous f) (d : E) (cut p : ℝ) :
    IsCompact (leftLoop f d cut p) :=
  (isCompact_Icc.image hf).union (axisPart_compact ..)

theorem rightLoop_compact {f : ℝ → E} (hf : Continuous f) (d : E) (cut p : ℝ) :
    IsCompact (rightLoop f d cut p) :=
  (isCompact_Icc.image hf).union (axisPart_compact ..)

theorem later_misses_cone {f : ℝ → E} {d : E} (height : E →ₗ[ℝ] ℝ)
    (hd : 0 < height d) (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d)
    (ordered : Aligned f d) {cut p q : ℝ} (hc : cut ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hit : f cut = p • d) (hpq : p < q) :
    q • d ∉ radial (leftLoop f d cut p) := by
  rintro ⟨⟨r, e⟩, ⟨hr, he⟩, h⟩
  change r • e = q • d at h
  change r ∈ Icc (0:ℝ) 1 at hr
  change e ∈ leftLoop f d cut p at he
  have hq : 0 < q := lt_of_le_of_lt hp.1 hpq
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  have hr' : 0 < r := by
    rcases hr.1.lt_or_eq with hr | hr
    · exact hr
    · subst r; rw [zero_smul] at h; exact ((smul_ne_zero hq.ne' hd') h.symm).elim
  rcases he with ⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩
  · have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hc.2⟩
    have hre : f u = (r⁻¹*q) • d := by
      rw [mul_smul, ← h, inv_smul_smul₀ hr'.ne']
    have hh := support u hu'
    rw [hre, map_smul, smul_eq_mul] at hh
    have hupper : r⁻¹*q ≤ 1 := by nlinarith
    have hrinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr').2 hr.2
    have hlower : q ≤ r⁻¹*q := by nlinarith
    have hout := ordered cut hc u hu' p hp (r⁻¹*q)
      ⟨hq.le.trans hlower, hupper⟩ hit hre (hpq.trans_le hlower)
    exact (not_lt_of_ge hu.2) hout
  · rw [← mul_smul] at h
    have heq := smul_left_injective ℝ hd' h
    have hx' : r*x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) hx.1]
    linarith [hx.2]

theorem earlier_misses_stationary {f : ℝ → E} {d : E} (hd : d ≠ 0)
    (ordered : Aligned f d) {cut p x : ℝ} (hc : cut ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hit : f cut = p • d) (hxp : x < p) :
    Disjoint (axisPart d 0 x) (rightLoop f d cut p) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ h
  rcases h with ⟨u, hu, he⟩ | ⟨y, hy, he⟩
  · have ho := ordered u ⟨hc.1.trans hu.1, hu.2⟩ cut hc s
      ⟨hs.1, hs.2.trans (hxp.le.trans hp.2)⟩ p hp he hit (hs.2.trans_lt hxp)
    exact (not_lt_of_ge hu.1) ho
  · have heq := smul_left_injective ℝ hd he
    linarith [hs.2, hy.1]

theorem aligned_clearances {f : ℝ → E} (hf : Continuous f) {d : E}
    (height : E →ₗ[ℝ] ℝ) (hd : 0 < height d)
    (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d) (order : Aligned f d)
    {cut p x q : ℝ} (hc : cut ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hit : f cut = p • d) (hxp : x < p) (hpq : p < q) :
    ∃ ε : ℝ, 0 < ε ∧
      Disjoint (cthickening ε (radial (leftLoop f d cut p))) (cthickening ε {q • d}) ∧
      Disjoint (cthickening ε (axisPart d 0 x)) (cthickening ε (rightLoop f d cut p)) := by
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  have h₁ : Disjoint (radial (leftLoop f d cut p)) {q • d} :=
    Set.disjoint_singleton_right.mpr (later_misses_cone height hd support order hc hp hit hpq)
  have h₂ := earlier_misses_stationary hd' order hc hp hit hxp
  obtain ⟨a, ha, hA⟩ := h₁.exists_cthickenings (radial_compact (leftLoop_compact hf ..)) isClosed_singleton
  obtain ⟨b, hb, hB⟩ := h₂.exists_cthickenings (axisPart_compact ..) (rightLoop_compact hf ..).isClosed
  exact ⟨min a b, lt_min ha hb,
    hA.mono (cthickening_mono (min_le_left ..) _) (cthickening_mono (min_le_left ..) _),
    hB.mono (cthickening_mono (min_le_right ..) _) (cthickening_mono (min_le_right ..) _)⟩

end Trefoil
