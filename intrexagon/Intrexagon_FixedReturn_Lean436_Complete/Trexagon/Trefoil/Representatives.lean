import TrexagonCompat
import Trefoil.Relabel

namespace Trefoil.Cone
open Set
open scoped Topology
set_option maxHeartbeats 650000

private noncomputable def reverseOuter (i : Fin 6) := outer₂ 1 (-i)
private def rotateInner (i : Fin 6) := Cone.inner 1 (i+4)

private noncomputable def path1 (t : ℝ) : Fin 6 → Point :=
  ![⟨0, 0, 0⟩,
    ⟨(1)*t + (2), (4)*t + (-4), (-12)*t + (16)⟩,
    ⟨(-1)*t + (2), (16)*t + (-9), ((-113/2))*t + (81)⟩,
    ⟨(1), 0, 0⟩,
    ⟨(1)*t + (1), (-1)*t + (-4), (17)*t + (8)⟩,
    ⟨(-1)*t + (3), (2)*t, (-51)*t + (55)⟩]

private theorem path1_at0 (t : ℝ) : path1 t 0 = ⟨0, 0, 0⟩ := rfl
private theorem path1_at1 (t : ℝ) : path1 t 1 = ⟨(1)*t + (2), (4)*t + (-4), (-12)*t + (16)⟩ := rfl
private theorem path1_at2 (t : ℝ) : path1 t 2 = ⟨(-1)*t + (2), (16)*t + (-9), ((-113/2))*t + (81)⟩ := rfl
private theorem path1_at3 (t : ℝ) : path1 t 3 = ⟨(1), 0, 0⟩ := rfl
private theorem path1_at4 (t : ℝ) : path1 t 4 = ⟨(1)*t + (1), (-1)*t + (-4), (17)*t + (8)⟩ := rfl
private theorem path1_at5 (t : ℝ) : path1 t 5 = ⟨(-1)*t + (3), (2)*t, (-51)*t + (55)⟩ := rfl

private theorem reverseOuter0123 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 1) (path1 t 2) (path1 t 3) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 1) (path1 t 2) (path1 t 3) = (-34)*t^2 + (186)*t + (-180) := by
    rw [path1_at0, path1_at1, path1_at2, path1_at3]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (34)*t^2 + (-186)*t + (180) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (34)*t^2 + (-186)*t + (180) = 28 + 152*(1-t)^3*(t-0)^0 + 270*(1-t)^2*(t-0)^1 + 118*(1-t)^1*(t-0)^2 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0124 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 1) (path1 t 2) (path1 t 4) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 1) (path1 t 2) (path1 t 4) = ((475/2))*t^3 + (233)*t^2 + (86)*t + (260) := by
    rw [path1_at0, path1_at1, path1_at2, path1_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < ((475/2))*t^3 + (233)*t^2 + (86)*t + (260) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show ((475/2))*t^3 + (233)*t^2 + (86)*t + (260) = 260 + 86*(1-t)^2*(t-0)^1 + 405*(1-t)^1*(t-0)^2 + (1113/2)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0125 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 1) (path1 t 2) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 1) (path1 t 2) (path1 t 5) = (-849)*t^3 + (235)*t^2 + (1593)*t + (-1090) := by
    rw [path1_at0, path1_at1, path1_at2, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (849)*t^3 + (-235)*t^2 + (-1593)*t + (1090) := by
    by_cases side : t ≤ (1/2)
    · have hb := side
      have ha' : 0 ≤ t-0 := by linarith only [ha]
      have hb' : 0 ≤ (1/2)-t := by linarith only [hb]
      rw [show (849)*t^3 + (-235)*t^2 + (-1593)*t + (1090) = (2727/8) + 5993*((1/2)-t)^3*(t-0)^0 + 11607*((1/2)-t)^2*(t-0)^1 + 4765*((1/2)-t)^1*(t-0)^2 by ring]
      positivity
    · have ha := le_of_not_ge side
      have ha' : 0 ≤ t-(1/2) := by linarith only [ha]
      have hb' : 0 ≤ 1-t := by linarith only [hb]
      rw [show (849)*t^3 + (-235)*t^2 + (-1593)*t + (1090) = (91/3) + (7453/3)*(1-t)^3*(t-(1/2))^0 + 2688*(1-t)^2*(t-(1/2))^1 + (1936/3)*(1-t)^0*(t-(1/2))^3 by ring]
      positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0134 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 1) (path1 t 3) (path1 t 4) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 1) (path1 t 3) (path1 t 4) = (-56)*t^2 + (68)*t + (-32) := by
    rw [path1_at0, path1_at1, path1_at3, path1_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (56)*t^2 + (-68)*t + (32) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (56)*t^2 + (-68)*t + (32) = (16/3) + (80/3)*(1-t)^3*(t-0)^0 + 12*(1-t)^2*(t-0)^1 + (44/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0135 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 1) (path1 t 3) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 1) (path1 t 3) (path1 t 5) = (180)*t^2 + (-392)*t + (220) := by
    rw [path1_at0, path1_at1, path1_at3, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (180)*t^2 + (-392)*t + (220) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (180)*t^2 + (-392)*t + (220) = 8 + 212*(1-t)^3*(t-0)^0 + 244*(1-t)^2*(t-0)^1 + 32*(1-t)^1*(t-0)^2 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0145 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 1) (path1 t 4) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 1) (path1 t 4) (path1 t 5) = (141)*t^3 + (191)*t^2 + (-362)*t + (-124) := by
    rw [path1_at0, path1_at1, path1_at4, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (-141)*t^3 + (-191)*t^2 + (362)*t + (124) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (-141)*t^3 + (-191)*t^2 + (362)*t + (124) = 124 + 362*(1-t)^2*(t-0)^1 + 533*(1-t)^1*(t-0)^2 + 30*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0234 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 2) (path1 t 3) (path1 t 4) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 2) (path1 t 3) (path1 t 4) = ((-431/2))*t^2 + (170)*t + (-252) := by
    rw [path1_at0, path1_at2, path1_at3, path1_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < ((431/2))*t^2 + (-170)*t + (252) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show ((431/2))*t^2 + (-170)*t + (252) = (586/3) + (170/3)*(1-t)^3*(t-0)^0 + (91/2)*(1-t)^1*(t-0)^2 + (613/6)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0235 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 2) (path1 t 3) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 2) (path1 t 3) (path1 t 5) = (703)*t^2 + (-1177)*t + (495) := by
    rw [path1_at0, path1_at2, path1_at3, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (703)*t^2 + (-1177)*t + (495) := by
    by_cases side : t ≤ (1/2)
    · have hb := side
      have ha' : 0 ≤ t-0 := by linarith only [ha]
      have hb' : 0 ≤ (1/2)-t := by linarith only [hb]
      rw [show (703)*t^2 + (-1177)*t + (495) = (329/4) + 3302*((1/2)-t)^3*(t-0)^0 + 5198*((1/2)-t)^2*(t-0)^1 + 1896*((1/2)-t)^1*(t-0)^2 by ring]
      positivity
    · have ha := le_of_not_ge side
      by_cases side : t ≤ (3/4)
      · have hb := side
        have ha' : 0 ≤ t-(1/2) := by linarith only [ha]
        have hb' : 0 ≤ (3/4)-t := by linarith only [hb]
        rw [show (703)*t^2 + (-1177)*t + (495) = (123/16) + 4772*((3/4)-t)^3*(t-(1/2))^0 + 6732*((3/4)-t)^2*(t-(1/2))^1 + 1960*((3/4)-t)^1*(t-(1/2))^2 by ring]
        positivity
      · have ha := le_of_not_ge side
        by_cases side : t ≤ (7/8)
        · have hb := side
          have ha' : 0 ≤ t-(3/4) := by linarith only [ha]
          have hb' : 0 ≤ (7/8)-t := by linarith only [hb]
          rw [show (703)*t^2 + (-1177)*t + (495) = (73/64) + 3352*((7/8)-t)^3*(t-(3/4))^0 + 2216*((7/8)-t)^2*(t-(3/4))^1 + 1136*((7/8)-t)^0*(t-(3/4))^3 by ring]
          positivity
        · have ha := le_of_not_ge side
          have ha' : 0 ≤ t-(7/8) := by linarith only [ha]
          have hb' : 0 ≤ 1-t := by linarith only [hb]
          rw [show (703)*t^2 + (-1177)*t + (495) = (215/64) + 3408*(1-t)^2*(t-(7/8))^1 + 12440*(1-t)^1*(t-(7/8))^2 + 9032*(1-t)^0*(t-(7/8))^3 by ring]
          positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0245 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 2) (path1 t 4) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 2) (path1 t 4) (path1 t 5) = ((941/2))*t^3 + ((487/2))*t^2 + (-958)*t + (811) := by
    rw [path1_at0, path1_at2, path1_at4, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < ((941/2))*t^3 + ((487/2))*t^2 + (-958)*t + (811) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show ((941/2))*t^3 + ((487/2))*t^2 + (-958)*t + (811) = (507/2) + (1115/2)*(1-t)^3*(t-0)^0 + (1429/2)*(1-t)^2*(t-0)^1 + (627/2)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter0345 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 0) (path1 t 3) (path1 t 4) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 0) (path1 t 3) (path1 t 4) (path1 t 5) = (17)*t^2 + (133)*t + (-220) := by
    rw [path1_at0, path1_at3, path1_at4, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (-17)*t^2 + (-133)*t + (220) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (-17)*t^2 + (-133)*t + (220) = 70 + 150*(1-t)^3*(t-0)^0 + 317*(1-t)^2*(t-0)^1 + 167*(1-t)^1*(t-0)^2 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter1234 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 1) (path1 t 2) (path1 t 3) (path1 t 4) ≠ 0 := by
  have poly : orient (path1 t 1) (path1 t 2) (path1 t 3) (path1 t 4) = ((475/2))*t^3 + ((215/2))*t^2 + (2)*t + (220) := by
    rw [path1_at1, path1_at2, path1_at3, path1_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < ((475/2))*t^3 + ((215/2))*t^2 + (2)*t + (220) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show ((475/2))*t^3 + ((215/2))*t^2 + (2)*t + (220) = 220 + 2*(1-t)^2*(t-0)^1 + (223/2)*(1-t)^1*(t-0)^2 + 347*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter1235 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 1) (path1 t 2) (path1 t 3) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 1) (path1 t 2) (path1 t 3) (path1 t 5) = (-849)*t^3 + (792)*t^2 + (622)*t + (-635) := by
    rw [path1_at1, path1_at2, path1_at3, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (849)*t^3 + (-792)*t^2 + (-622)*t + (635) := by
    by_cases side : t ≤ (1/2)
    · have hb := side
      have ha' : 0 ≤ t-0 := by linarith only [ha]
      have hb' : 0 ≤ (1/2)-t := by linarith only [hb]
      rw [show (849)*t^3 + (-792)*t^2 + (-622)*t + (635) = (1857/8) + 3223*((1/2)-t)^3*(t-0)^0 + 7181*((1/2)-t)^2*(t-0)^1 + 3109*((1/2)-t)^1*(t-0)^2 by ring]
      positivity
    · have ha := le_of_not_ge side
      have ha' : 0 ≤ t-(1/2) := by linarith only [ha]
      have hb' : 0 ≤ 1-t := by linarith only [hb]
      rw [show (849)*t^3 + (-792)*t^2 + (-622)*t + (635) = (79/6) + (5255/3)*(1-t)^3*(t-(1/2))^0 + 2146*(1-t)^2*(t-(1/2))^1 + (1364/3)*(1-t)^0*(t-(1/2))^3 by ring]
      positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter1245 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 1) (path1 t 2) (path1 t 4) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 1) (path1 t 2) (path1 t 4) (path1 t 5) = (-757)*t^3 + ((109/2))*t^2 + (911)*t + (-415) := by
    rw [path1_at1, path1_at2, path1_at4, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (757)*t^3 + ((-109/2))*t^2 + (-911)*t + (415) := by
    by_cases side : t ≤ (1/2)
    · have hb := side
      have ha' : 0 ≤ t-0 := by linarith only [ha]
      have hb' : 0 ≤ (1/2)-t := by linarith only [hb]
      rw [show (757)*t^3 + ((-109/2))*t^2 + (-911)*t + (415) = (81/2) + 2996*((1/2)-t)^3*(t-0)^0 + 5344*((1/2)-t)^2*(t-0)^1 + 1591*((1/2)-t)^1*(t-0)^2 by ring]
      positivity
    · have ha := le_of_not_ge side
      by_cases side : t ≤ (3/4)
      · have hb := side
        by_cases side : t ≤ (5/8)
        · have hb := side
          have ha' : 0 ≤ t-(1/2) := by linarith only [ha]
          have hb' : 0 ≤ (5/8)-t := by linarith only [hb]
          rw [show (757)*t^3 + ((-109/2))*t^2 + (-911)*t + (415) = (4685/512) + 16051*((5/8)-t)^3*(t-(1/2))^0 + 22697*((5/8)-t)^2*(t-(1/2))^1 + 5889*((5/8)-t)^1*(t-(1/2))^2 by ring]
          positivity
        · have ha := le_of_not_ge side
          have ha' : 0 ≤ t-(5/8) := by linarith only [ha]
          have hb' : 0 ≤ (3/4)-t := by linarith only [hb]
          rw [show (757)*t^3 + ((-109/2))*t^2 + (-911)*t + (415) = (1361/256) + 1963*((3/4)-t)^3*(t-(5/8))^0 + 5030*((3/4)-t)^1*(t-(5/8))^2 + 7750*((3/4)-t)^0*(t-(5/8))^3 by ring]
          positivity
      · have ha := le_of_not_ge side
        have ha' : 0 ≤ t-(3/4) := by linarith only [ha]
        have hb' : 0 ≤ 1-t := by linarith only [hb]
        rw [show (757)*t^3 + ((-109/2))*t^2 + (-911)*t + (415) = (1309/64) + 4555*(1-t)^2*(t-(3/4))^1 + 15705*(1-t)^1*(t-(3/4))^2 + 11907*(1-t)^0*(t-(3/4))^3 by ring]
        positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter1345 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 1) (path1 t 3) (path1 t 4) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 1) (path1 t 3) (path1 t 4) (path1 t 5) = (-141)*t^3 + (62)*t^2 + (35)*t + (156) := by
    rw [path1_at1, path1_at3, path1_at4, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (-141)*t^3 + (62)*t^2 + (35)*t + (156) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (-141)*t^3 + (62)*t^2 + (35)*t + (156) = 112 + 44*(1-t)^3*(t-0)^0 + 167*(1-t)^2*(t-0)^1 + 264*(1-t)^1*(t-0)^2 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter2345 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path1 t 2) (path1 t 3) (path1 t 4) (path1 t 5) ≠ 0 := by
  have poly : orient (path1 t 2) (path1 t 3) (path1 t 4) (path1 t 5) = ((-941/2))*t^3 + (692)*t^2 + (-256)*t + (-284) := by
    rw [path1_at2, path1_at3, path1_at4, path1_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < ((941/2))*t^3 + (-692)*t^2 + (256)*t + (284) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show ((941/2))*t^3 + (-692)*t^2 + (256)*t + (284) = 224 + 60*(1-t)^3*(t-0)^0 + 436*(1-t)^2*(t-0)^1 + (189/2)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem reverseOuter_path (s : Time) : GeneralPosition (path1 s) :=
  ⟨reverseOuter0123 s s.property.1 s.property.2,
   reverseOuter0124 s s.property.1 s.property.2,
   reverseOuter0125 s s.property.1 s.property.2,
   reverseOuter0134 s s.property.1 s.property.2,
   reverseOuter0135 s s.property.1 s.property.2,
   reverseOuter0145 s s.property.1 s.property.2,
   reverseOuter0234 s s.property.1 s.property.2,
   reverseOuter0235 s s.property.1 s.property.2,
   reverseOuter0245 s s.property.1 s.property.2,
   reverseOuter0345 s s.property.1 s.property.2,
   reverseOuter1234 s s.property.1 s.property.2,
   reverseOuter1235 s s.property.1 s.property.2,
   reverseOuter1245 s s.property.1 s.property.2,
   reverseOuter1345 s s.property.1 s.property.2,
   reverseOuter2345 s s.property.1 s.property.2⟩

private noncomputable def path2 (t : ℝ) : Fin 6 → Point :=
  ![⟨(1)*t, (5)*t, (25)*t⟩,
    ⟨(1)*t + (2), (-2)*t + (-4), (-52)*t + (16)⟩,
    ⟨(-2)*t + (2), (-3)*t + (-9), (-9)*t + (81)⟩,
    ⟨(1)*t + (1), 0, 0⟩,
    ⟨(1)*t + (1), (4)*t + (-4), (-33)*t + (8)⟩,
    ⟨(-2)*t + (3), (-12)*t, (89)*t + (55)⟩]

private theorem path2_at0 (t : ℝ) : path2 t 0 = ⟨(1)*t, (5)*t, (25)*t⟩ := rfl
private theorem path2_at1 (t : ℝ) : path2 t 1 = ⟨(1)*t + (2), (-2)*t + (-4), (-52)*t + (16)⟩ := rfl
private theorem path2_at2 (t : ℝ) : path2 t 2 = ⟨(-2)*t + (2), (-3)*t + (-9), (-9)*t + (81)⟩ := rfl
private theorem path2_at3 (t : ℝ) : path2 t 3 = ⟨(1)*t + (1), 0, 0⟩ := rfl
private theorem path2_at4 (t : ℝ) : path2 t 4 = ⟨(1)*t + (1), (4)*t + (-4), (-33)*t + (8)⟩ := rfl
private theorem path2_at5 (t : ℝ) : path2 t 5 = ⟨(-2)*t + (3), (-12)*t, (89)*t + (55)⟩ := rfl

private theorem rotateInner0123 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 1) (path2 t 2) (path2 t 3) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 1) (path2 t 2) (path2 t 3) = (-630)*t^3 + (642)*t^2 + (-96)*t + (-180) := by
    rw [path2_at0, path2_at1, path2_at2, path2_at3]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (630)*t^3 + (-642)*t^2 + (96)*t + (180) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (630)*t^3 + (-642)*t^2 + (96)*t + (180) = 30 + 150*(1-t)^3*(t-0)^0 + 546*(1-t)^2*(t-0)^1 + 234*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0124 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 1) (path2 t 2) (path2 t 4) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 1) (path2 t 2) (path2 t 4) = (987)*t^3 + (-524)*t^2 + (138)*t + (260) := by
    rw [path2_at0, path2_at1, path2_at2, path2_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (987)*t^3 + (-524)*t^2 + (138)*t + (260) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (987)*t^3 + (-524)*t^2 + (138)*t + (260) = (532/3) + (248/3)*(1-t)^3*(t-0)^0 + 386*(1-t)^2*(t-0)^1 + (2051/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0125 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 1) (path2 t 2) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 1) (path2 t 2) (path2 t 5) = (-4137)*t^3 + (2081)*t^2 + (-1648)*t + (-1090) := by
    rw [path2_at0, path2_at1, path2_at2, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (4137)*t^3 + (-2081)*t^2 + (1648)*t + (1090) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (4137)*t^3 + (-2081)*t^2 + (1648)*t + (1090) = 1090 + 1648*(1-t)^2*(t-0)^1 + 1215*(1-t)^1*(t-0)^2 + 3704*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0134 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 1) (path2 t 3) (path2 t 4) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 1) (path2 t 3) (path2 t 4) = (-9)*t^2 + (16)*t + (-32) := by
    rw [path2_at0, path2_at1, path2_at3, path2_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (9)*t^2 + (-16)*t + (32) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (9)*t^2 + (-16)*t + (32) = (73/3) + (23/3)*(1-t)^3*(t-0)^0 + 7*(1-t)^2*(t-0)^1 + (2/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0135 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 1) (path2 t 3) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 1) (path2 t 3) (path2 t 5) = (630)*t^3 + (-903)*t^2 + (359)*t + (220) := by
    rw [path2_at0, path2_at1, path2_at3, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (630)*t^3 + (-903)*t^2 + (359)*t + (220) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (630)*t^3 + (-903)*t^2 + (359)*t + (220) = (475/3) + (185/3)*(1-t)^3*(t-0)^0 + 544*(1-t)^2*(t-0)^1 + (443/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0145 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 1) (path2 t 4) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 1) (path2 t 4) (path2 t 5) = (-987)*t^3 + (992)*t^2 + (-425)*t + (-124) := by
    rw [path2_at0, path2_at1, path2_at4, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (987)*t^3 + (-992)*t^2 + (425)*t + (124) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (987)*t^3 + (-992)*t^2 + (425)*t + (124) = (230/3) + (142/3)*(1-t)^3*(t-0)^0 + 567*(1-t)^2*(t-0)^1 + (1402/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0234 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 2) (path2 t 3) (path2 t 4) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 2) (path2 t 3) (path2 t 4) = (-795)*t^3 + (550)*t^2 + (-53)*t + (-252) := by
    rw [path2_at0, path2_at2, path2_at3, path2_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (795)*t^3 + (-550)*t^2 + (53)*t + (252) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (795)*t^3 + (-550)*t^2 + (53)*t + (252) = 104 + 148*(1-t)^3*(t-0)^0 + 497*(1-t)^2*(t-0)^1 + 446*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0235 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 2) (path2 t 3) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 2) (path2 t 3) (path2 t 5) = (2145)*t^3 + (-1375)*t^2 + (979)*t + (495) := by
    rw [path2_at0, path2_at2, path2_at3, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (2145)*t^3 + (-1375)*t^2 + (979)*t + (495) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (2145)*t^3 + (-1375)*t^2 + (979)*t + (495) = 495 + 979*(1-t)^2*(t-0)^1 + 583*(1-t)^1*(t-0)^2 + 1749*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0245 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 2) (path2 t 4) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 2) (path2 t 4) (path2 t 5) = (1860)*t^3 + (-404)*t^2 + (402)*t + (811) := by
    rw [path2_at0, path2_at2, path2_at4, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (1860)*t^3 + (-404)*t^2 + (402)*t + (811) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (1860)*t^3 + (-404)*t^2 + (402)*t + (811) = 811 + 402*(1-t)^2*(t-0)^1 + 400*(1-t)^1*(t-0)^2 + 1858*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner0345 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 0) (path2 t 3) (path2 t 4) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 0) (path2 t 3) (path2 t 4) (path2 t 5) = (-795)*t^3 + (910)*t^2 + (-320)*t + (-220) := by
    rw [path2_at0, path2_at3, path2_at4, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (795)*t^3 + (-910)*t^2 + (320)*t + (220) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (795)*t^3 + (-910)*t^2 + (320)*t + (220) = 130 + 90*(1-t)^3*(t-0)^0 + 590*(1-t)^2*(t-0)^1 + 295*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner1234 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 1) (path2 t 2) (path2 t 3) (path2 t 4) ≠ 0 := by
  have poly : orient (path2 t 1) (path2 t 2) (path2 t 3) (path2 t 4) = (822)*t^3 + (-607)*t^2 + (165)*t + (220) := by
    rw [path2_at1, path2_at2, path2_at3, path2_at4]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (822)*t^3 + (-607)*t^2 + (165)*t + (220) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (822)*t^3 + (-607)*t^2 + (165)*t + (220) = (383/3) + (277/3)*(1-t)^3*(t-0)^0 + 442*(1-t)^2*(t-0)^1 + (1417/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner1235 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 1) (path2 t 2) (path2 t 3) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 1) (path2 t 2) (path2 t 3) (path2 t 5) = (-1992)*t^3 + (967)*t^2 + (-932)*t + (-635) := by
    rw [path2_at1, path2_at2, path2_at3, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (1992)*t^3 + (-967)*t^2 + (932)*t + (635) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (1992)*t^3 + (-967)*t^2 + (932)*t + (635) = 635 + 932*(1-t)^2*(t-0)^1 + 897*(1-t)^1*(t-0)^2 + 1957*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner1245 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 1) (path2 t 2) (path2 t 4) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 1) (path2 t 2) (path2 t 4) (path2 t 5) = (-2277)*t^3 + (1209)*t^2 + (-959)*t + (-415) := by
    rw [path2_at1, path2_at2, path2_at4, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (2277)*t^3 + (-1209)*t^2 + (959)*t + (415) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (2277)*t^3 + (-1209)*t^2 + (959)*t + (415) = 415 + 959*(1-t)^2*(t-0)^1 + 709*(1-t)^1*(t-0)^2 + 2027*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner1345 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 1) (path2 t 3) (path2 t 4) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 1) (path2 t 3) (path2 t 4) (path2 t 5) = (822)*t^3 + (-976)*t^2 + (448)*t + (156) := by
    rw [path2_at1, path2_at3, path2_at4, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (822)*t^3 + (-976)*t^2 + (448)*t + (156) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (822)*t^3 + (-976)*t^2 + (448)*t + (156) = (388/3) + (80/3)*(1-t)^3*(t-0)^0 + 528*(1-t)^2*(t-0)^1 + (962/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner2345 (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1) :
    orient (path2 t 2) (path2 t 3) (path2 t 4) (path2 t 5) ≠ 0 := by
  have poly : orient (path2 t 2) (path2 t 3) (path2 t 4) (path2 t 5) = (285)*t^3 + (-611)*t^2 + (310)*t + (-284) := by
    rw [path2_at2, path2_at3, path2_at4, path2_at5]
    simp only [orient,Prod.mk_sub_mk]
    ring
  have hp : 0 < (-285)*t^3 + (611)*t^2 + (-310)*t + (284) := by
    have ha' : 0 ≤ t-0 := by linarith only [ha]
    have hb' : 0 ≤ 1-t := by linarith only [hb]
    rw [show (-285)*t^3 + (611)*t^2 + (-310)*t + (284) = (542/3) + (310/3)*(1-t)^3*(t-0)^0 + 301*(1-t)^1*(t-0)^2 + (358/3)*(1-t)^0*(t-0)^3 by ring]
    positivity
  rw [poly]; linarith only [hp]

private theorem rotateInner_path (s : Time) : GeneralPosition (path2 s) :=
  ⟨rotateInner0123 s s.property.1 s.property.2,
   rotateInner0124 s s.property.1 s.property.2,
   rotateInner0125 s s.property.1 s.property.2,
   rotateInner0134 s s.property.1 s.property.2,
   rotateInner0135 s s.property.1 s.property.2,
   rotateInner0145 s s.property.1 s.property.2,
   rotateInner0234 s s.property.1 s.property.2,
   rotateInner0235 s s.property.1 s.property.2,
   rotateInner0245 s s.property.1 s.property.2,
   rotateInner0345 s s.property.1 s.property.2,
   rotateInner1234 s s.property.1 s.property.2,
   rotateInner1235 s s.property.1 s.property.2,
   rotateInner1245 s s.property.1 s.property.2,
   rotateInner1345 s s.property.1 s.property.2,
   rotateInner2345 s s.property.1 s.property.2⟩

private theorem path_type (v : ℝ → Fin 6 → Point) {u w : Fin 6 → Point}
    (g : ∀ s : Time, GeneralPosition (v s.val)) (start : v 0 = u) (finish : v 1 = w)
    (hc : Continuous (fun s : Time => toSpace ∘ v s.val)) : SamePolygonType u w := by
  have he := hexagon_family (fun s : Time => v s) g hc 0 1
  change AmbientIsotopic (range (polygonMap (toSpace ∘ v 0))) (range (polygonMap (toSpace ∘ v 1))) at he
  rwa [start,finish] at he

private theorem path1_type : SamePolygonType (outer₁ 1) reverseOuter := by
  apply path_type path1 reverseOuter_path
  · funext i; fin_cases i <;> norm_num [path1,outer₁]
  · funext i; fin_cases i
    · change path1 1 0 = outer₂ 1 0
      simp [path1,outer₂,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
    · change path1 1 1 = outer₂ 1 5
      simp [path1,outer₂,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path1 1 2 = outer₂ 1 4
      simp [path1,outer₂,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path1 1 3 = outer₂ 1 3
      simp [path1,outer₂,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
    · change path1 1 4 = outer₂ 1 2
      simp [path1,outer₂,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path1 1 5 = outer₂ 1 1
      simp [path1,outer₂,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
  · apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro k
    fin_cases i <;> fin_cases k <;> simp [path1,toSpace,Function.comp_def] <;> fun_prop

private theorem path2_type : SamePolygonType (outer₁ 1) rotateInner := by
  apply path_type path2 rotateInner_path
  · funext i; fin_cases i <;> norm_num [path2,outer₁]
  · funext i; fin_cases i
    · change path2 1 0 = Cone.inner 1 4
      simp [path2,Cone.inner,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path2 1 1 = Cone.inner 1 5
      simp [path2,Cone.inner,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path2 1 2 = Cone.inner 1 0
      simp [path2,Cone.inner,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path2 1 3 = Cone.inner 1 1
      simp [path2,Cone.inner,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path2 1 4 = Cone.inner 1 2
      simp [path2,Cone.inner,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
    · change path2 1 5 = Cone.inner 1 3
      simp [path2,Cone.inner,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
      all_goals norm_num
  · apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro k
    fin_cases i <;> fin_cases k <;> simp [path2,toSpace,Function.comp_def] <;> fun_prop

theorem all_cone_models {b : ℝ} (hb : b ∈ Ioo 0 2) :
    SamePolygonType (outer₁ b) (outer₁ 1) ∧ SamePolygonType (outer₂ b) (outer₁ 1) ∧
    SamePolygonType (Cone.inner b) (outer₁ 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := cone_families_at_one hb
  have e₂ := path1_type
  have e₃ := path2_type
  change AmbientIsotopic _ (range (polygonMap (fun i => (toSpace ∘ outer₂ 1) (-i)))) at e₂
  change AmbientIsotopic _ (range (polygonMap (fun i => (toSpace ∘ Cone.inner 1) (i+4)))) at e₃
  rw [polygon_range_reverse] at e₂
  rw [polygon_range_rotate] at e₃
  exact ⟨h₁,h₂.trans e₂.symm,h₃.trans e₃.symm⟩

end Trefoil.Cone
