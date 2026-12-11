import TrexagonCompat
import StationaryAlignedEndpoint
import StationaryInteriorInversions

namespace Trefoil.Cone
open Set Filter Metric OneHole.Extraction PhysicalWall
open scoped Topology
open private inverted_of_unaligned from PhysicalWallTransition
noncomputable section

structure StationaryInteriorGeometry (K : AnalyticKnot) (a t c : ℝ) where
  endLevel : ℝ
  apexLevel : ℝ
  apex_inside : apexLevel ∈ Ioo 0 endLevel
  apex_time : c ∈ Ioo a t
  anchor : LateralHit K a 0 apexLevel
  terminal : LateralHit K t endLevel apexLevel
  apex : ApexHit K c apexLevel
  adverse : apex.vertical 0 < 0
  ordinary : ∀ (s x : ℝ), s ∈ Ioo a t → x ∈ Ioo 0 endLevel → x ≠ apexLevel →
    K.curve s = toSpace (x,0,0) → Nonempty (LateralHit K s x apexLevel)

namespace StationaryInteriorGeometry

theorem before_apex {K : AnalyticKnot} {a t c s x : ℝ}
    (D : StationaryInteriorGeometry K a t c) (span : t<a+1)
    (noHexagon : ¬HasTrefoilHexagon K)
    (hs : s ∈ Ioo a c) (hx : x ∈ Ioo 0 D.endLevel)
    (hit : K.curve s = toSpace (x,0,0)) : x < D.apexLevel := by
  have ne : x ≠ D.apexLevel := by
    intro e
    apply curve_distinct_short K hs.2 (by linarith [D.apex_time.2,hs.1])
    rw [D.apex.at_rail,hit,e]
  by_contra bad
  have px : D.apexLevel < x := lt_of_le_of_ne (le_of_not_gt bad) (Ne.symm ne)
  obtain ⟨C⟩ := D.ordinary s x ⟨hs.1,hs.2.trans D.apex_time.2⟩ hx ne hit
  exact noHexagon (stationary_interior_inversion_lower D.apex_inside.1 px hx.2
    hs.1 hs.2 D.apex_time.2 span D.anchor C D.apex D.terminal D.adverse)

theorem after_apex {K : AnalyticKnot} {a t c s x : ℝ}
    (D : StationaryInteriorGeometry K a t c) (span : t<a+1)
    (noHexagon : ¬HasTrefoilHexagon K)
    (hs : s ∈ Ioo c t) (hx : x ∈ Ioo 0 D.endLevel)
    (hit : K.curve s = toSpace (x,0,0)) : D.apexLevel < x := by
  have ne : x ≠ D.apexLevel := by
    intro e
    apply curve_distinct_short K hs.1 (by linarith [D.apex_time.1,hs.2])
    rw [hit,D.apex.at_rail,e]
  by_contra bad
  have xp : x < D.apexLevel := lt_of_le_of_ne (le_of_not_gt bad) ne
  obtain ⟨B⟩ := D.ordinary s x ⟨D.apex_time.1.trans hs.1,hs.2⟩ hx ne hit
  exact noHexagon (stationary_interior_inversion hx.1 xp D.apex_inside.2
    D.apex_time.1 hs.1 hs.2 span D.anchor D.apex B D.terminal D.adverse)

theorem ordered_hits {K : AnalyticKnot} {a t c s r x y : ℝ}
    (D : StationaryInteriorGeometry K a t c) (span : t<a+1)
    (noHexagon : ¬HasTrefoilHexagon K)
    (hs : s ∈ Ioo a t) (hr : r ∈ Ioo a t) (sr : s<r)
    (hx : x ∈ Ioo 0 D.endLevel) (hy : y ∈ Ioo 0 D.endLevel)
    (hitS : K.curve s = toSpace (x,0,0))
    (hitR : K.curve r = toSpace (y,0,0)) : x<y := by
  have neq : x ≠ y := by
    intro e
    apply curve_distinct_short K sr (by linarith [hs.1,hr.2])
    rw [hitR,hitS,e]
  have apex_value {u z : ℝ} (hit : K.curve u = toSpace (z,0,0)) (eq : u=c) :
      z=D.apexLevel := by
    subst u
    have h := congrArg (fun v : Space => v 0) (hit.symm.trans D.apex.at_rail)
    simpa [toSpace] using! h
  rcases lt_trichotomy s c with sc|sc|cs
  · have xp := D.before_apex span noHexagon ⟨hs.1,sc⟩ hx hitS
    rcases lt_trichotomy r c with rc|rc|cr
    · have yp := D.before_apex span noHexagon ⟨hr.1,rc⟩ hy hitR
      by_contra bad
      have yx : y<x := lt_of_le_of_ne (le_of_not_gt bad) (Ne.symm neq)
      obtain ⟨C⟩ := D.ordinary s x hs hx xp.ne hitS
      obtain ⟨B⟩ := D.ordinary r y hr hy yp.ne hitR
      exact noHexagon (stationary_endpoint_inversion hy.1 yx xp
        hs.1 sr rc (by linarith [D.apex_time.2]) D.anchor C B D.apex)
    · rwa [apex_value hitR rc]
    · exact xp.trans (D.after_apex span noHexagon ⟨cr,hr.2⟩ hy hitR)
  · rw [apex_value hitS sc]
    exact D.after_apex span noHexagon ⟨by linarith,hr.2⟩ hy hitR
  · have cr := cs.trans sr
    have px := D.after_apex span noHexagon ⟨cs,hs.2⟩ hx hitS
    have py := D.after_apex span noHexagon ⟨cr,hr.2⟩ hy hitR
    by_contra bad
    have yx : y<x := lt_of_le_of_ne (le_of_not_gt bad) (Ne.symm neq)
    obtain ⟨C⟩ := D.ordinary s x hs hx px.ne' hitS
    obtain ⟨B⟩ := D.ordinary r y hr hy py.ne' hitR
    exact noHexagon (stationary_initial_endpoint_inversion py yx hx.2
      cs sr hr.2 (by linarith [D.apex_time.1]) D.apex C B D.terminal)

theorem no_inversion {K : AnalyticKnot} {a t c : ℝ}
    (D : StationaryInteriorGeometry K a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    ¬Inverted (source K a t) (axis K a t) := by
  intro inv
  obtain ⟨s,r,x,y,as,sr,rt,x0,xy,y1,atR,atS⟩ :=
    alternating_quadrisecant ha ht inv
  have dp : 0<D.endLevel := D.apex_inside.1.trans D.apex_inside.2
  have coordinate (q : ℝ) :
      edge (K.curve a) (K.curve t) q = toSpace (q*D.endLevel,0,0) := by
    rw [D.anchor.at_rail,D.terminal.at_rail]
    ext j
    fin_cases j <;> simp [edge,toSpace,PiLp.add_apply,PiLp.smul_apply]
  have xp : x*D.endLevel ∈ Ioo 0 D.endLevel :=
    ⟨mul_pos x0 dp, by nlinarith [mul_pos (sub_pos.mpr (xy.trans y1)) dp]⟩
  have yp : y*D.endLevel ∈ Ioo 0 D.endLevel :=
    ⟨mul_pos (x0.trans xy) dp, by nlinarith [mul_pos (sub_pos.mpr y1) dp]⟩
  have order := D.ordered_hits ht.2 noHexagon ⟨as,sr.trans rt⟩ ⟨as.trans sr,rt⟩
    sr yp xp (atS.trans (coordinate y)) (atR.trans (coordinate x))
  exact (not_lt_of_gt (mul_lt_mul_of_pos_right xy dp)) order

theorem aligned {K : AnalyticKnot} {a t c : ℝ}
    (D : StationaryInteriorGeometry K a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    Aligned (source K a t) (axis K a t) := by
  by_contra h
  exact D.no_inversion ha ht noHexagon (inverted_of_unaligned
    (sub_ne_zero.mpr (Cap.distinct_anchor K ha ht).symm) h)

end StationaryInteriorGeometry
end
end Trefoil.Cone
