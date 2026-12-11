import TrexagonCompat
import Mathlib.Tactic

namespace Trefoil.Cone

abbrev Point := ℝ × ℝ × ℝ

def orient (o a b c : Point) : ℝ :=
  let u := a - o
  let v := b - o
  let w := c - o
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

noncomputable def outer₁ (b : ℝ) : Fin 6 → Point :=
  ![⟨0, 0, 0⟩, ⟨2, -4, 16⟩, ⟨2, -9, 81⟩, ⟨b, 0, 0⟩, ⟨b, -4, 16/(3 - b)⟩, ⟨3, 0, 55⟩]

theorem outer₁_0123 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 3)) = 180 * b := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 3)) := he.symm ▸ (by positivity : (0:ℝ) < 180 * b)
  linarith only [hp]

theorem outer₁_0124 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 4) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 4) * (3-b) = 170 * b * (2-b) + 350 * (2-b)^2 := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 4) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 170 * b * (2-b) + 350 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_0125 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 5)) = 1090 := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 2) (outer₁ b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 1090)
  linarith only [hp]

theorem outer₁_0134 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 3) (outer₁ b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 3) (outer₁ b 4)) * (3-b) = 64 * b * (2-b) := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 3) (outer₁ b 4)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 64 * b * (2-b))
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_0135 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 3) (outer₁ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 3) (outer₁ b 5) = 220 * b := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 3) (outer₁ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 220 * b)
  linarith only [hp]

theorem outer₁_0145 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 4) (outer₁ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 4) (outer₁ b 5)) * (3-b) = 14 * b * (2-b) + 234 * (2-b)^2 := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₁ b 0) (outer₁ b 1) (outer₁ b 4) (outer₁ b 5)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 14 * b * (2-b) + 234 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_0234 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 3) (outer₁ b 4)) * (3-b) = 90 * b^2 + 414 * b * (2-b) := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 3) (outer₁ b 4)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 90 * b^2 + 414 * b * (2-b))
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_0235 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 3) (outer₁ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 3) (outer₁ b 5) = 495 * b := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 3) (outer₁ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 495 * b)
  linarith only [hp]

theorem outer₁_0245 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 4) (outer₁ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 4) (outer₁ b 5) * (3-b) = 545/2 * b^2 + 2117/2 * b * (2-b) + 291 * (2-b)^2 := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₁ b 0) (outer₁ b 2) (outer₁ b 4) (outer₁ b 5) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 545/2 * b^2 + 2117/2 * b * (2-b) + 291 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_0345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 0) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 0) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5)) = 220 * b := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (outer₁ b 0) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 220 * b)
  linarith only [hp]

theorem outer₁_1234 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) * (3-b) = 90 * b * (2-b) + 350 * (2-b)^2 := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 90 * b * (2-b) + 350 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_1235 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) (outer₁ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) (outer₁ b 5)) = 90 * b + 545 * (2-b) := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 3) (outer₁ b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 90 * b + 545 * (2-b))
  linarith only [hp]

theorem outer₁_1245 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 4) (outer₁ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 4) (outer₁ b 5)) * (3-b) = 375/2 * b * (2-b) + 1285/2 * (2-b)^2 := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₁ b 1) (outer₁ b 2) (outer₁ b 4) (outer₁ b 5)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 375/2 * b * (2-b) + 1285/2 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₁_1345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₁ b 1) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₁ b 1) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5) = 156 * (2-b) := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₁ b 1) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 156 * (2-b))
  linarith only [hp]

theorem outer₁_2345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5)) = 90 * b + 194 * (2-b) := by
    simp [outer₁, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₁ b 2) (outer₁ b 3) (outer₁ b 4) (outer₁ b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 90 * b + 194 * (2-b))
  linarith only [hp]

noncomputable def outer₂ (b : ℝ) : Fin 6 → Point :=
  ![⟨0, 0, 0⟩, ⟨2, 2, 4⟩, ⟨2, -5, 25⟩, ⟨b, 0, 0⟩, ⟨b, 7, 49/(3 - b)⟩, ⟨3, 0, 4⟩]

theorem outer₂_0123 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) = 70 * b := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) := he.symm ▸ (by positivity : (0:ℝ) < 70 * b)
  linarith only [hp]

theorem outer₂_0124 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 4)) * (3-b) = 210 * b^2 + 532 * b * (2-b) + 392 * (2-b)^2 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 4)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 210 * b^2 + 532 * b * (2-b) + 392 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_0125 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 5) = 154 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 2) (outer₂ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 154)
  linarith only [hp]

theorem outer₂_0134 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 3) (outer₂ b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 3) (outer₂ b 4)) * (3-b) = 35 * b^2 + 7 * b * (2-b) := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 3) (outer₂ b 4)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 35 * b^2 + 7 * b * (2-b))
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_0135 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 3) (outer₂ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 3) (outer₂ b 5)) = 8 * b := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 3) (outer₂ b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 8 * b)
  linarith only [hp]

theorem outer₂_0145 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 4) (outer₂ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 4) (outer₂ b 5) * (3-b) = 125/2 * b^2 + 107 * b * (2-b) + 105/2 * (2-b)^2 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₂ b 0) (outer₂ b 1) (outer₂ b 4) (outer₂ b 5) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 125/2 * b^2 + 107 * b * (2-b) + 105/2 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_0234 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) * (3-b) = 210 * b^2 + 385 * b * (2-b) := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 210 * b^2 + 385 * b * (2-b))
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_0235 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 3) (outer₂ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 3) (outer₂ b 5) = 20 * b := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 3) (outer₂ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 20 * b)
  linarith only [hp]

theorem outer₂_0245 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 4) (outer₂ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 4) (outer₂ b 5)) * (3-b) = 291 * b^2 + 1613/2 * b * (2-b) + 1071/2 * (2-b)^2 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₂ b 0) (outer₂ b 2) (outer₂ b 4) (outer₂ b 5)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 291 * b^2 + 1613/2 * b * (2-b) + 1071/2 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_0345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 0) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 0) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) = 28 * b := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₂ b 0) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 28 * b)
  linarith only [hp]

theorem outer₂_1234 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) (outer₂ b 4)) * (3-b) = 245 * b * (2-b) + 392 * (2-b)^2 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) (outer₂ b 4)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 245 * b * (2-b) + 392 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_1235 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) (outer₂ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) (outer₂ b 5) = 35 * b + 77 * (2-b) := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 3) (outer₂ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 35 * b + 77 * (2-b))
  linarith only [hp]

theorem outer₂_1245 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 4) (outer₂ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 4) (outer₂ b 5)) * (3-b) = 105 * b^2 + 455/2 * b * (2-b) + 161/2 * (2-b)^2 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₂ b 1) (outer₂ b 2) (outer₂ b 4) (outer₂ b 5)) * (3-b) := he.symm ▸ (by positivity : (0:ℝ) < 105 * b^2 + 455/2 * b * (2-b) + 161/2 * (2-b)^2)
  have hv := (mul_pos_iff_of_pos_right hd).mp hp
  linarith only [hv]

theorem outer₂_1345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (outer₂ b 1) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (outer₂ b 1) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5)) = 70 := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < -(orient (outer₂ b 1) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 70)
  linarith only [hp]

theorem outer₂_2345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) = 210 * b + 357 * (2-b) := by
    simp [outer₂, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals field_simp [ne_of_gt hd] <;> ring
  have hp : 0 < orient (outer₂ b 2) (outer₂ b 3) (outer₂ b 4) (outer₂ b 5) := he.symm ▸ (by positivity : (0:ℝ) < 210 * b + 357 * (2-b))
  linarith only [hp]

def inner (b : ℝ) : Fin 6 → Point :=
  ![⟨0, -12, 72⟩, ⟨2, 0, 0⟩, ⟨2, 0, -25⟩, ⟨b, 12*b - 24, 288 - 144*b⟩, ⟨b, 10 - 5*b, 50 - 25*b⟩, ⟨3, -6, -36⟩]

theorem inner_0123 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 0) (inner b 1) (inner b 2) (inner b 3) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 0) (inner b 1) (inner b 2) (inner b 3)) = 300 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 0) (inner b 1) (inner b 2) (inner b 3)) := he.symm ▸ (by positivity : (0:ℝ) < 300 * (2-b))
  linarith only [hp]

theorem inner_0124 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (inner b 0) (inner b 1) (inner b 2) (inner b 4) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (inner b 0) (inner b 1) (inner b 2) (inner b 4) = 550 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (inner b 0) (inner b 1) (inner b 2) (inner b 4) := he.symm ▸ (by positivity : (0:ℝ) < 550 * (2-b))
  linarith only [hp]

theorem inner_0125 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 0) (inner b 1) (inner b 2) (inner b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 0) (inner b 1) (inner b 2) (inner b 5)) = 600 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 0) (inner b 1) (inner b 2) (inner b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 600)
  linarith only [hp]

theorem inner_0134 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 0) (inner b 1) (inner b 3) (inner b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 0) (inner b 1) (inner b 3) (inner b 4)) = 2244 * (2-b)^2 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 0) (inner b 1) (inner b 3) (inner b 4)) := he.symm ▸ (by positivity : (0:ℝ) < 2244 * (2-b)^2)
  linarith only [hp]

theorem inner_0135 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (inner b 0) (inner b 1) (inner b 3) (inner b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (inner b 0) (inner b 1) (inner b 3) (inner b 5) = 2592 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (inner b 0) (inner b 1) (inner b 3) (inner b 5) := he.symm ▸ (by positivity : (0:ℝ) < 2592 * (2-b))
  linarith only [hp]

theorem inner_0145 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 0) (inner b 1) (inner b 4) (inner b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 0) (inner b 1) (inner b 4) (inner b 5)) = 264 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 0) (inner b 1) (inner b 4) (inner b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 264 * (2-b))
  linarith only [hp]

theorem inner_0234 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 0) (inner b 2) (inner b 3) (inner b 4) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 0) (inner b 2) (inner b 3) (inner b 4)) = 425 * b * (2-b) + 2244 * (2-b)^2 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 0) (inner b 2) (inner b 3) (inner b 4)) := he.symm ▸ (by positivity : (0:ℝ) < 425 * b * (2-b) + 2244 * (2-b)^2)
  linarith only [hp]

theorem inner_0235 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (inner b 0) (inner b 2) (inner b 3) (inner b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (inner b 0) (inner b 2) (inner b 3) (inner b 5) = 300 * b + 2142 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (inner b 0) (inner b 2) (inner b 3) (inner b 5) := he.symm ▸ (by positivity : (0:ℝ) < 300 * b + 2142 * (2-b))
  linarith only [hp]

theorem inner_0245 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (inner b 0) (inner b 2) (inner b 4) (inner b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (inner b 0) (inner b 2) (inner b 4) (inner b 5) = 300 * b + 561 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (inner b 0) (inner b 2) (inner b 4) (inner b 5) := he.symm ▸ (by positivity : (0:ℝ) < 300 * b + 561 * (2-b))
  linarith only [hp]

theorem inner_0345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 0) (inner b 3) (inner b 4) (inner b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 0) (inner b 3) (inner b 4) (inner b 5)) = 1428 * b * (2-b) + 3366 * (2-b)^2 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 0) (inner b 3) (inner b 4) (inner b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 1428 * b * (2-b) + 3366 * (2-b)^2)
  linarith only [hp]

theorem inner_1234 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (inner b 1) (inner b 2) (inner b 3) (inner b 4) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (inner b 1) (inner b 2) (inner b 3) (inner b 4) = 425 * (2-b)^2 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (inner b 1) (inner b 2) (inner b 3) (inner b 4) := he.symm ▸ (by positivity : (0:ℝ) < 425 * (2-b)^2)
  linarith only [hp]

theorem inner_1235 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 1) (inner b 2) (inner b 3) (inner b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 1) (inner b 2) (inner b 3) (inner b 5)) = 450 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 1) (inner b 2) (inner b 3) (inner b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 450 * (2-b))
  linarith only [hp]

theorem inner_1245 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 1) (inner b 2) (inner b 4) (inner b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 1) (inner b 2) (inner b 4) (inner b 5)) = 25 * (2-b) := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 1) (inner b 2) (inner b 4) (inner b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 25 * (2-b))
  linarith only [hp]

theorem inner_1345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    0 < orient (inner b 1) (inner b 3) (inner b 4) (inner b 5) := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : orient (inner b 1) (inner b 3) (inner b 4) (inner b 5) = 306 * (2-b)^2 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < orient (inner b 1) (inner b 3) (inner b 4) (inner b 5) := he.symm ▸ (by positivity : (0:ℝ) < 306 * (2-b)^2)
  linarith only [hp]

theorem inner_2345 {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    orient (inner b 2) (inner b 3) (inner b 4) (inner b 5) < 0 := by
  obtain ⟨hb, hb₂⟩ := hb
  have hs : 0 < 2 - b := sub_pos.mpr hb₂
  have hd : 0 < 3 - b := by linarith
  have he : -(orient (inner b 2) (inner b 3) (inner b 4) (inner b 5)) = 425/2 * b * (2-b) + 663/2 * (2-b)^2 := by
    simp [inner, orient, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk, Prod.mk_sub_mk]
    all_goals ring
  have hp : 0 < -(orient (inner b 2) (inner b 3) (inner b 4) (inner b 5)) := he.symm ▸ (by positivity : (0:ℝ) < 425/2 * b * (2-b) + 663/2 * (2-b)^2)
  linarith only [hp]

end Trefoil.Cone
