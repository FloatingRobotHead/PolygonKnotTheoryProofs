import TrexagonCompat
import Trefoil.Families

namespace Trefoil.Cone

noncomputable section

private def bridge (a t : ℝ) : Fin 6 → Point :=
  ![(-t, 0, 0),
    (2 * a + t, -4 * a, 16 * a - t/4),
    (2 * a, -9 * a - t, 81 * a),
    (a, t, 0),
    (a + t/2, -4 * a - t/4, 8 * a - t),
    (3 * a + t/4, -t/4, 55 * a + t)]

private theorem bridge_at_0 (a t : ℝ) : bridge a t 0 = (-t, 0, 0) := rfl
private theorem bridge_at_1 (a t : ℝ) : bridge a t 1 = (2 * a + t, -4 * a, 16 * a - t/4) := rfl
private theorem bridge_at_2 (a t : ℝ) : bridge a t 2 = (2 * a, -9 * a - t, 81 * a) := rfl
private theorem bridge_at_3 (a t : ℝ) : bridge a t 3 = (a, t, 0) := rfl
private theorem bridge_at_4 (a t : ℝ) : bridge a t 4 = (a + t/2, -4 * a - t/4, 8 * a - t) := rfl
private theorem bridge_at_5 (a t : ℝ) : bridge a t 5 = (3 * a + t/4, -t/4, 55 * a + t) := rfl

private theorem bridge_general {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (pos : 0 < a ∨ 0 < t) : GeneralPosition (bridge a t) := by
  constructor
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 0) (bridge a t 1) (bridge a t 2) (bridge a t 3)) =
        (180) * a^3 * t^0 + (1185/4) * a^2 * t^1 + (133) * a^1 * t^2 + (1/2) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_1, bridge_at_2, bridge_at_3]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_gt
    have volume : (orient (bridge a t 0) (bridge a t 1) (bridge a t 2) (bridge a t 4)) =
        (260) * a^3 * t^0 + (977/4) * a^2 * t^1 + (58) * a^1 * t^2 + (27/16) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_1, bridge_at_2, bridge_at_4]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 0) (bridge a t 1) (bridge a t 2) (bridge a t 5)) =
        (1090) * a^3 * t^0 + (4165/4) * a^2 * t^1 + (1167/16) * a^1 * t^2 + (9/4) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_1, bridge_at_2, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 0) (bridge a t 1) (bridge a t 3) (bridge a t 4)) =
        (32) * a^3 * t^0 + (39) * a^2 * t^1 + (267/16) * a^1 * t^2 + (25/16) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_1, bridge_at_3, bridge_at_4]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_gt
    have volume : (orient (bridge a t 0) (bridge a t 1) (bridge a t 3) (bridge a t 5)) =
        (220) * a^3 * t^0 + (282) * a^2 * t^1 + (1485/16) * a^1 * t^2 + (19/8) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_1, bridge_at_3, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 0) (bridge a t 1) (bridge a t 4) (bridge a t 5)) =
        (124) * a^3 * t^0 + (161/2) * a^2 * t^1 + (191/8) * a^1 * t^2 + (63/64) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_1, bridge_at_4, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 0) (bridge a t 2) (bridge a t 3) (bridge a t 4)) =
        (252) * a^3 * t^0 + (1353/4) * a^2 * t^1 + (551/4) * a^1 * t^2 + (2) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_2, bridge_at_3, bridge_at_4]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_gt
    have volume : (orient (bridge a t 0) (bridge a t 2) (bridge a t 3) (bridge a t 5)) =
        (495) * a^3 * t^0 + (1623/4) * a^2 * t^1 + (1/2) * a^1 * t^2 + (2) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_2, bridge_at_3, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_gt
    have volume : (orient (bridge a t 0) (bridge a t 2) (bridge a t 4) (bridge a t 5)) =
        (811) * a^3 * t^0 + (1827/2) * a^2 * t^1 + (1271/16) * a^1 * t^2 + (9/4) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_2, bridge_at_4, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 0) (bridge a t 3) (bridge a t 4) (bridge a t 5)) =
        (220) * a^3 * t^0 + (1067/4) * a^2 * t^1 + (371/4) * a^1 * t^2 + (13/4) * a^0 * t^3 := by
      rw [bridge_at_0, bridge_at_3, bridge_at_4, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_gt
    have volume : (orient (bridge a t 1) (bridge a t 2) (bridge a t 3) (bridge a t 4)) =
        (220) * a^3 * t^0 + (965/4) * a^2 * t^1 + (1119/16) * a^1 * t^2 + (7/4) * a^0 * t^3 := by
      rw [bridge_at_1, bridge_at_2, bridge_at_3, bridge_at_4]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 1) (bridge a t 2) (bridge a t 3) (bridge a t 5)) =
        (635) * a^3 * t^0 + (2485/4) * a^2 * t^1 + (129/4) * a^1 * t^2 + (17/8) * a^0 * t^3 := by
      rw [bridge_at_1, bridge_at_2, bridge_at_3, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 1) (bridge a t 2) (bridge a t 4) (bridge a t 5)) =
        (415) * a^3 * t^0 + (583/2) * a^2 * t^1 + (221/8) * a^1 * t^2 + (45/64) * a^0 * t^3 := by
      rw [bridge_at_1, bridge_at_2, bridge_at_4, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_gt
    have volume : (orient (bridge a t 1) (bridge a t 3) (bridge a t 4) (bridge a t 5)) =
        (156) * a^3 * t^0 + (539/4) * a^2 * t^1 + (325/8) * a^1 * t^2 + (107/64) * a^0 * t^3 := by
      rw [bridge_at_1, bridge_at_3, bridge_at_4, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity
  · apply ne_of_lt
    apply neg_pos.mp
    have volume : -(orient (bridge a t 2) (bridge a t 3) (bridge a t 4) (bridge a t 5)) =
        (284) * a^3 * t^0 + (1745/4) * a^2 * t^1 + (543/16) * a^1 * t^2 + (3/2) * a^0 * t^3 := by
      rw [bridge_at_2, bridge_at_3, bridge_at_4, bridge_at_5]
      simp only [orient, Prod.mk_sub_mk]
      ring
    rw [volume]
    rcases pos with ha' | ht' <;> positivity

end
end Trefoil.Cone
