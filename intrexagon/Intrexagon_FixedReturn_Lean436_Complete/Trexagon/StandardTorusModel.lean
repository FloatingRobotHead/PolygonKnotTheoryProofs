import TrexagonCompat
import StandardTorusCrossings
import SideCanonicalModel

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set Real Trefoil.Diagram StandardMatch
noncomputable section

private theorem screen_standard (i : Fin 6) (t : Ico (0:ℝ) 1) :
    planar (polygonMap standardVertices (i,t))=strand standardShape i t ∧
    polygonMap standardVertices (i,t) 2=height 1 (1/4) i t := by
  fin_cases i <;> simp [planar,polygonMap,standardVertices,vertices,edge,strand,height,Fin.isValue,
    PiLp.add_apply,PiLp.smul_apply] <;> first | rfl | constructor <;> first | rfl | ring

theorem standard_crossings_match_torus {i j : Fin 6} (ij : i<j) (s t : Ico (0:ℝ) 1)
    (cross : planar (polygonMap standardVertices (i,s))=planar (polygonMap standardVertices (j,t))) :
    ∃ θ k : ℝ, 0<k ∧ align (planar (polygonMap standardVertices (i,s)))=k • torusScreen θ ∧
      torusScreen (θ-π)=torusScreen θ ∧
      ((polygonMap standardVertices (i,s) 2 < polygonMap standardVertices (j,t) 2) ↔
        torusHeight θ < torusHeight (θ-π)) := by
  obtain ⟨screenS,heightS⟩ := screen_standard i s
  obtain ⟨screenT,heightT⟩ := screen_standard j t
  rw [screenS,screenT] at cross
  rw [screenS,heightS,heightT]
  obtain ⟨hc,hd,ho,flip⟩ := clockwise_heights
  obtain ⟨hcHeight,hdHeight,hpHeight⟩ := alternating_heights standardShape (q:=1) (h:=1/4)
    (by norm_num) (by norm_num [standardShape, Shape.dTime])
  rcases (crossings_iff standardShape ij s.property t.property).mp cross with
    ⟨rfl,rfl,hs,ht⟩|⟨rfl,rfl,hs,ht⟩|⟨rfl,rfl,hs,ht⟩
  · rw [hs,ht]
    refine ⟨π/6,272,by norm_num,(crosses _).1 ?_,(torus_visits _).mpr ?_,?_⟩
    · norm_num [Fin.isValue,strand,standardShape,Shape.cTime]
    · simp [show 3*(π/6)=π/2 by ring]
    · rw [flip,hc]; exact iff_of_false (not_lt.mpr hcHeight.le) (by norm_num)
  · rw [hs,ht]
    refine ⟨-(π/6),544,by norm_num,(crosses _).2.1 ?_,(torus_visits _).mpr ?_,?_⟩
    · change ((1-standardShape.dTime)*standardShape.s,(1-standardShape.dTime)*standardShape.v-standardShape.dTime*standardShape.b)=(2/5,0)
      norm_num [standardShape,Shape.dTime]
    · simp [show 3*(-(π/6))= -(π/2) by ring]
    · rw [flip,hd]; norm_num [hdHeight]
  · rw [hs,ht]
    refine ⟨-(π/2),160,by norm_num,(crosses _).2.2 ?_,(torus_visits _).mpr ?_,?_⟩
    · change (0,(1-standardShape.onLR 0)*(-standardShape.b)+standardShape.onLR 0)=(0,0)
      norm_num [standardShape,Shape.onLR]
    · simp [show 3*(-(π/2))= -(π/2+π) by ring,cos_add]
    · rw [flip,ho]; exact iff_of_false (not_lt.mpr hpHeight.le) (by norm_num)

end
end Trefoil.OneHole.Extraction.SideDiagram
