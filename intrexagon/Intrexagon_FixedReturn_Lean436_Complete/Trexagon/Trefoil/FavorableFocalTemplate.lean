import TrexagonCompat
import StationaryConeReference

namespace Trefoil.FocusCases
open Set Cone
open private continuous_toSpace from Trefoil.Families
noncomputable section
set_option maxHeartbeats 3500000

noncomputable def favorableTemplate (b : ℝ) : Fin 6 → Point :=
  ![(0,12,72),(0,-8,32),(2,0,-15*(2-b)),(2,0,15*(2-b)),
    (b,0,0),(3,b-8,-(8-b)^2)]

private theorem favorableTemplate_0 (b : ℝ) : favorableTemplate b 0 = (0,12,72) := rfl
private theorem favorableTemplate_1 (b : ℝ) : favorableTemplate b 1 = (0,-8,32) := rfl
private theorem favorableTemplate_2 (b : ℝ) : favorableTemplate b 2 = (2,0,-15*(2-b)) := rfl
private theorem favorableTemplate_3 (b : ℝ) : favorableTemplate b 3 = (2,0,15*(2-b)) := rfl
private theorem favorableTemplate_4 (b : ℝ) : favorableTemplate b 4 = (b,0,0) := rfl
private theorem favorableTemplate_5 (b : ℝ) : favorableTemplate b 5 = (3,b-8,-(8-b)^2) := rfl

private theorem favorableTemplate_gp (b : ℝ) (lo : 0<b) (hi : b<2) :
    GeneralPosition (favorableTemplate b) := by
  constructor
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 1) (favorableTemplate b 2) (favorableTemplate b 3) = -1200*(b-2) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 1200*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 1) (favorableTemplate b 2) (favorableTemplate b 4) = -60*(b-2)*(5*b-16) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 480*(2-b)^2+180*b^1*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 1) (favorableTemplate b 2) (favorableTemplate b 5) = -20*(b-2)*(2*b+21) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 210*(2-b)^2+250*b^1*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 1) (favorableTemplate b 3) (favorableTemplate b 4) = 60*(b-2)*(5*b+16) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 480*(2-b)^2+780*b^1*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 1) (favorableTemplate b 3) (favorableTemplate b 5) = -20*(b-2)*(2*b-69) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 690*(2-b)^2+650*b^1*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 1) (favorableTemplate b 4) (favorableTemplate b 5) = -20*(b-2)*(b^2-12*b+72) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 360*(2-b)^3+600*b^1*(2-b)^2+260*b^2*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 2) (favorableTemplate b 3) (favorableTemplate b 4) = 360*(b-2)^2 := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 360*(2-b)^2 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 2) (favorableTemplate b 3) (favorableTemplate b 5) = 60*(b-2)^2 := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 60*(2-b)^2 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 2) (favorableTemplate b 4) (favorableTemplate b 5) = 3*(b-58)*(b-2)^2 := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 87*(2-b)^3+84*b^1*(2-b)^2 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 0) (favorableTemplate b 3) (favorableTemplate b 4) (favorableTemplate b 5) = -3*(b-2)^2*(9*b-122) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 183*(2-b)^3+156*b^1*(2-b)^2 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 1) (favorableTemplate b 2) (favorableTemplate b 3) (favorableTemplate b 4) = -240*(b-2)^2 := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 240*(2-b)^2 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 1) (favorableTemplate b 2) (favorableTemplate b 3) (favorableTemplate b 5) = 60*(b-12)*(b-2) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 360*(2-b)^2+300*b^1*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 1) (favorableTemplate b 2) (favorableTemplate b 4) (favorableTemplate b 5) = (b-2)*(23*b^2-160*b+408) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 102*(2-b)^3+124*b^1*(2-b)^2+45*b^2*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 1) (favorableTemplate b 3) (favorableTemplate b 4) (favorableTemplate b 5) = -(b-2)*(7*b^2+160*b-1128) := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 282*(2-b)^3+484*b^1*(2-b)^2+195*b^2*(2-b)^1 := by ring
         _ > 0 := by positivity
  · have eq : orient (favorableTemplate b 2) (favorableTemplate b 3) (favorableTemplate b 4) (favorableTemplate b 5) = -30*(b-8)*(b-2)^2 := by
      simp only [favorableTemplate_0, favorableTemplate_1, favorableTemplate_2, favorableTemplate_3, favorableTemplate_4, favorableTemplate_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0<b := by linarith
    have hr : 0<(2-b) := by linarith
    calc _ = 120*(2-b)^3+90*b^1*(2-b)^2 := by ring
         _ > 0 := by positivity

private noncomputable def bridge (t : ℝ) : Fin 6 → Point :=
  ![(-2*t,12-16*t,72-136*t),
     (-2*t,-t-8,32-356*t),
     (2-3*t,0,15*t-15),
     (2-3*t,-4*t,15-47*t),
     (1-4*t,0,-220*t),
     (3-3*t,7*t-7,49*t-49)]

private theorem bridge_0 (t : ℝ) : bridge t 0 = (-2*t,12-16*t,72-136*t) := rfl
private theorem bridge_1 (t : ℝ) : bridge t 1 = (-2*t,-t-8,32-356*t) := rfl
private theorem bridge_2 (t : ℝ) : bridge t 2 = (2-3*t,0,15*t-15) := rfl
private theorem bridge_3 (t : ℝ) : bridge t 3 = (2-3*t,-4*t,15-47*t) := rfl
private theorem bridge_4 (t : ℝ) : bridge t 4 = (1-4*t,0,-220*t) := rfl
private theorem bridge_5 (t : ℝ) : bridge t 5 = (3-3*t,7*t-7,49*t-49) := rfl

private theorem bridge_gp (t : ℝ) (lo : 0≤t) (hi : t≤1) :
    GeneralPosition (bridge t) := by
  constructor
  · have eq : orient (bridge t 0) (bridge t 1) (bridge t 2) (bridge t 3) = -10*(t-2)*(181*t^2-153*t+60) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (1228799/128)*((1/2)-t)^3+(1812477/128)*t^1*((1/2)-t)^2+(1256957/128)*t^2*((1/2)-t)^1+(441599/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      have hl : 0≤(t-(1/2)) := by linarith
      have hr : 0≤(1-t) := by linarith
      calc _ = (441599/128)*(1-t)^3+(1392637/128)*(t-(1/2))^1*(1-t)^2+(2083837/128)*(t-(1/2))^2*(1-t)^1+(901119/128)*(t-(1/2))^3 + 1/1024 := by ring
           _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 1) (bridge t 2) (bridge t 4) = -5*(1862*t^3-2503*t^2+1017*t+132) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (675839/128)*((1/2)-t)^3+(4631037/128)*t^1*((1/2)-t)^2+(4030717/128)*t^2*((1/2)-t)^1+(1267199/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      have hl : 0≤(t-(1/2)) := by linarith
      have hr : 0≤(1-t) := by linarith
      calc _ = (1267199/128)*(1-t)^3+(3572477/128)*(t-(1/2))^1*(1-t)^2+(3714557/128)*(t-(1/2))^2*(1-t)^1+(2600959/128)*(t-(1/2))^3 + 1/1024 := by ring
           _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 1) (bridge t 2) (bridge t 5) = 5*(410*t^3-153*t^2-205*t+92) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (471039/128)*((1/2)-t)^3+(888317/128)*t^1*((1/2)-t)^2+(167677/128)*t^2*((1/2)-t)^1+(12799/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      by_cases left : t≤(3/4)
      · have upper := left
        by_cases left : t≤(5/8)
        · have upper := left
          have hl : 0≤(t-(1/2)) := by linarith
          have hr : 0≤((5/8)-t) := by linarith
          calc _ = (12799/2)*((5/8)-t)^3+(6077/2)*(t-(1/2))^1*((5/8)-t)^2+(10717/2)*(t-(1/2))^2*((5/8)-t)^1+(21539/2)*(t-(1/2))^3 + 1/1024 := by ring
               _ > 0 := by positivity
        · have lower := le_of_not_ge left
          have hl : 0≤(t-(5/8)) := by linarith
          have hr : 0≤((3/4)-t) := by linarith
          calc _ = (21539/2)*((3/4)-t)^3+(118517/2)*(t-(5/8))^1*((3/4)-t)^2+(221677/2)*(t-(5/8))^2*((3/4)-t)^1+(128799/2)*(t-(5/8))^3 + 1/1024 := by ring
               _ > 0 := by positivity
      · have lower := le_of_not_ge left
        have hl : 0≤(t-(3/4)) := by linarith
        have hr : 0≤(1-t) := by linarith
        calc _ = (128799/16)*(1-t)^3+(715837/16)*(t-(3/4))^1*(1-t)^2+(1291517/16)*(t-(3/4))^2*(1-t)^1+(737279/16)*(t-(3/4))^3 + 1/1024 := by ring
             _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 1) (bridge t 3) (bridge t 4) = -5*(1138*t^3-1529*t^2+471*t+252) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (1290239/1024)*(1-t)^3+(6282237/1024)*t^1*(1-t)^2+(865277/1024)*t^2*(1-t)^1+(1699839/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 1) (bridge t 3) (bridge t 5) = 5*(772*t^3-1545*t^2+833*t-268) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (1372159/128)*((1/2)-t)^3+(1983997/128)*t^1*((1/2)-t)^2+(1829117/128)*t^2*((1/2)-t)^1+(723199/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      have hl : 0≤(t-(1/2)) := by linarith
      have hr : 0≤(1-t) := by linarith
      calc _ = (723199/128)*(1-t)^3+(2510077/128)*(t-(1/2))^1*(1-t)^2+(3345917/128)*(t-(1/2))^2*(1-t)^1+(1064959/128)*(t-(1/2))^3 + 1/1024 := by ring
           _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 1) (bridge t 4) (bridge t 5) = 5*(2682*t^3-3441*t^2+1387*t+244) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (1249279/1024)*(1-t)^3+(10849277/1024)*t^1*(1-t)^2+(332797/1024)*t^2*(1-t)^1+(4464639/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 2) (bridge t 3) (bridge t 4) = -12*(46*t^3-121*t^2+53*t-30) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (368639/1024)*(1-t)^3+(454653/1024)*t^1*(1-t)^2+(1290237/1024)*t^2*(1-t)^1+(638975/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 2) (bridge t 3) (bridge t 5) = -2*(149*t^3-358*t^2+175*t-30) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (61439/128)*((1/2)-t)^3+(5117/128)*t^1*((1/2)-t)^2+(9213/128)*t^2*((1/2)-t)^1+(27391/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      have hl : 0≤(t-(1/2)) := by linarith
      have hr : 0≤(1-t) := by linarith
      calc _ = (27391/128)*(1-t)^3+(155133/128)*(t-(1/2))^1*(1-t)^2+(296957/128)*(t-(1/2))^2*(1-t)^1+(131071/128)*(t-(1/2))^3 + 1/1024 := by ring
           _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 2) (bridge t 4) (bridge t 5) = -2158*t^3+1481*t^2-32*t-171 := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (175103/128)*((1/2)-t)^3+(541693/128)*t^1*((1/2)-t)^2+(178941/128)*t^2*((1/2)-t)^1+(88575/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      have hl : 0≤(t-(1/2)) := by linarith
      have hr : 0≤(1-t) := by linarith
      calc _ = (88575/128)*(1-t)^3+(352509/128)*(t-(1/2))^1*(1-t)^2+(888829/128)*(t-(1/2))^2*(1-t)^1+(901119/128)*(t-(1/2))^3 + 1/1024 := by ring
           _ > 0 := by positivity
  · have eq : orient (bridge t 0) (bridge t 3) (bridge t 4) (bridge t 5) = -2114*t^3+2947*t^2-676*t+339 := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (347135/1024)*(1-t)^3+(349181/1024)*t^1*(1-t)^2+(2674685/1024)*t^2*(1-t)^1+(507903/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 1) (bridge t 2) (bridge t 3) (bridge t 4) = -2*(1181*t^3-586*t^2-147*t+120) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    by_cases left : t≤(1/2)
    · have upper := left
      have hl : 0≤t := by linarith
      have hr : 0≤((1/2)-t) := by linarith
      calc _ = (245759/128)*((1/2)-t)^3+(586749/128)*t^1*((1/2)-t)^2+(136189/128)*t^2*((1/2)-t)^1+(97535/128)*t^3 + 1/1024 := by ring
           _ > 0 := by positivity
    · have lower := le_of_not_ge left
      have hl : 0≤(t-(1/2)) := by linarith
      have hr : 0≤(1-t) := by linarith
      calc _ = (97535/128)*(1-t)^3+(449021/128)*(t-(1/2))^1*(1-t)^2+(1212413/128)*(t-(1/2))^2*(1-t)^1+(1163263/128)*(t-(1/2))^3 + 1/1024 := by ring
           _ > 0 := by positivity
  · have eq : orient (bridge t 1) (bridge t 2) (bridge t 3) (bridge t 5) = -2*(149*t^3-1263*t^2+940*t-330) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (675839/1024)*(1-t)^3+(102397/1024)*t^1*(1-t)^2+(763901/1024)*t^2*(1-t)^1+(1032191/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 1) (bridge t 2) (bridge t 4) (bridge t 5) = -4208*t^3+5406*t^2-2907*t-271 := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (277503/1024)*(1-t)^3+(3809277/1024)*t^1*(1-t)^2+(1250301/1024)*t^2*(1-t)^1+(2027519/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 1) (bridge t 3) (bridge t 4) (bridge t 5) = -5974*t^3+4782*t^2-1091*t-961 := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_lt
    apply neg_pos.mp
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (984063/1024)*(1-t)^3+(4069373/1024)*t^1*(1-t)^2+(289789/1024)*t^2*(1-t)^1+(3321855/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity
  · have eq : orient (bridge t 2) (bridge t 3) (bridge t 4) (bridge t 5) = 2*(149*t^3+365*t^2-179*t+105) := by
      simp only [bridge_0, bridge_1, bridge_2, bridge_3, bridge_4, bridge_5]; norm_num [orient] <;> ring
    rw [eq]
    apply ne_of_gt
    have hl : 0≤t := by linarith
    have hr : 0≤(1-t) := by linarith
    calc _ = (215039/1024)*(1-t)^3+(278525/1024)*t^1*(1-t)^2+(659453/1024)*t^2*(1-t)^1+(901119/1024)*t^3 + 1/1024 := by ring
         _ > 0 := by positivity

private noncomputable def reference : Fin 6 → Point :=
  ![(2,-4,16),(2,-9,81),(1,0,0),(1,-4,8),(3,0,55),(0,0,0)]

private theorem reference_0 : reference 0 = (2,-4,16) := rfl
private theorem reference_1 : reference 1 = (2,-9,81) := rfl
private theorem reference_2 : reference 2 = (1,0,0) := rfl
private theorem reference_3 : reference 3 = (1,-4,8) := rfl
private theorem reference_4 : reference 4 = (3,0,55) := rfl
private theorem reference_5 : reference 5 = (0,0,0) := rfl

private noncomputable def spin (t : ℝ) (q : Point) : Point :=
  ((2*t-1)*q.1+2*t*(1-t)*(4-3*t)*q.2.2,q.2.1,
    -2*t*(1-t)*q.1+(2*t-1)*(4-3*t)*q.2.2)

private theorem spin_gp (t : ℝ) (lo : 0≤t) (hi : t≤1) :
    GeneralPosition (fun i => spin t (reference i)) := by
  have g : GeneralPosition reference := by
    constructor <;> simp only [reference_0, reference_1, reference_2, reference_3, reference_4, reference_5] <;> norm_num [orient]
  have determinant : 0<(4-3*t)*((2*t-1)^2+(2*t*(1-t))^2) := by
    apply mul_pos (by linarith)
    by_cases eq : 2*t-1=0
    · obtain rfl : t=1/2 := by linarith
      norm_num
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero eq) (sq_nonneg _)
  have one (a b c d : Point) (h : orient a b c d≠0) :
      orient (spin t a) (spin t b) (spin t c) (spin t d)≠0 := by
    have eq : orient (spin t a) (spin t b) (spin t c) (spin t d)=
        ((4-3*t)*((2*t-1)^2+(2*t*(1-t))^2))*orient a b c d := by
      simp [spin,orient]; ring
    rw [eq]; exact mul_ne_zero determinant.ne' h
  exact ⟨one _ _ _ _ g.h0123,one _ _ _ _ g.h0124,one _ _ _ _ g.h0125,
    one _ _ _ _ g.h0134,one _ _ _ _ g.h0135,one _ _ _ _ g.h0145,
    one _ _ _ _ g.h0234,one _ _ _ _ g.h0235,one _ _ _ _ g.h0245,one _ _ _ _ g.h0345,
    one _ _ _ _ g.h1234,one _ _ _ _ g.h1235,one _ _ _ _ g.h1245,
    one _ _ _ _ g.h1345,one _ _ _ _ g.h2345⟩

theorem favorable_template_certified {b : ℝ} (hb : b∈Ioo (0:ℝ) 2) :
    GeneralPosition (favorableTemplate b) ∧
    AmbientIsotopic (range (polygonMap (toSpace ∘ favorableTemplate b))) (torusTrefoil false) := by
  refine ⟨favorableTemplate_gp b hb.1 hb.2,?_⟩
  letI : PreconnectedSpace Spacing := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have cf : Continuous (fun s : Spacing => toSpace ∘ favorableTemplate s.val) := by
    apply continuous_pi; intro i; apply continuous_toSpace.comp
    fin_cases i <;> simp [favorableTemplate] <;> (repeat' apply And.intro) <;> fun_prop
  have vary := hexagon_family _ (fun s : Spacing => favorableTemplate_gp s s.property.1 s.property.2)
    cf ⟨b,hb⟩ ⟨1,by constructor <;> norm_num⟩
  have bridgeMove : SamePolygonType (bridge 0) (bridge 1) := by
    apply hexagon_family (fun s : Time => bridge s.val)
      (fun s => bridge_gp _ s.property.1 s.property.2) _ 0 1
    apply continuous_pi; intro i; apply continuous_toSpace.comp
    fin_cases i <;> simp [bridge] <;> (repeat' apply And.intro) <;> fun_prop
  change SamePolygonType (favorableTemplate b) (favorableTemplate 1) at vary
  have a : favorableTemplate 1=bridge 0 := by funext i; fin_cases i <;> norm_num [favorableTemplate,bridge,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
  have c : bridge 1=fun i => spin 0 (reference i) := by
    funext i; fin_cases i <;> norm_num [bridge,reference,spin,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk]
  rw [a] at vary
  rw [c] at bridgeMove
  have spinMove : SamePolygonType (fun i => spin 0 (reference i)) reference := by
    have h := hexagon_family (fun t : Time => fun i => spin t (reference i))
      (fun t => spin_gp t t.property.1 t.property.2) (by
        apply continuous_pi; intro i; apply continuous_toSpace.comp
        dsimp [spin]; fun_prop) 0 1
    change SamePolygonType (fun i => spin 0 (reference i)) (fun i => spin 1 (reference i)) at h
    have last : (fun i => spin 1 (reference i))=reference := by
      funext i; obtain ⟨x,y,z⟩ := reference i; norm_num [spin]
    rwa [last] at h
  have rotate : reference = fun i => outer₁ 1 (i+1) := by
    funext i
    fin_cases i
    · change (2,-4,16) = (2,-4,16); norm_num
    · change (2,-9,81) = (2,-9,81); norm_num
    · change (1,0,0) = (1,0,0); norm_num
    · change (1,-4,8) = (1,-4,16/(3-1)); norm_num
    · change (3,0,55) = (3,0,55); norm_num
    · change (0,0,0) = (0,0,0); norm_num
  have move := vary.trans (bridgeMove.trans spinMove)
  change AmbientIsotopic _ (range (polygonMap (toSpace ∘ reference))) at move
  rw [rotate] at move
  change AmbientIsotopic _ (range (polygonMap (fun i => (toSpace ∘ outer₁ 1) (i+1)))) at move
  rw [polygon_range_rotate] at move
  exact move.trans outer_one_is_torus_trefoil

end
end Trefoil.FocusCases
