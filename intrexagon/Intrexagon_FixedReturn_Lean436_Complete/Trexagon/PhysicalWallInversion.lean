import TrexagonCompat
import PhysicalWallTransition

namespace Trefoil.PhysicalWall
open Set

theorem alternating_quadrisecant {K : AnalyticKnot} {a t : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (inv : Inverted (source K a t) (axis K a t)) :
    ∃ s r x y : ℝ, a<s ∧ s<r ∧ r<t ∧ 0<x ∧ x<y ∧ y<1 ∧
      K.curve r=edge (K.curve a) (K.curve t) x ∧ K.curve s=edge (K.curve a) (K.curve t) y := by
  obtain ⟨u,hu,v,hv,c,hc,d,hd,eu,ev,cd,vu⟩ := inv
  let par (w : ℝ) := (1-w)*t+w*a
  have at' := ht.1
  have dn : axis K a t≠0 := sub_ne_zero.mpr (Cap.distinct_anchor K ha ht).symm
  have rev (w : ℝ) (hw : w∈Icc (0:ℝ) 1) : par w∈Icc a t := by
    dsimp [par]; constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr at'.le)]
    · nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr at'.le)]
  have sr : par u < par v := by dsimp [par]; nlinarith [mul_pos (sub_pos.mpr vu) (sub_pos.mpr at')]
  have cu := rev u hu
  have cv := rev v hv
  have identify (w k : ℝ) (e : source K a t w=k • axis K a t) :
      K.curve (par w)=edge (K.curve a) (K.curve t) (1-k) := by
    change K.curve (par w)-K.curve t=k • (K.curve a-K.curve t) at e
    rw [sub_eq_iff_eq_add.mp e]; unfold edge; module
  have sgt : a<par u := by
    by_contra e
    have eq := le_antisymm (le_of_not_gt e) cu.1
    change K.curve (par u)-K.curve t=c • axis K a t at eu
    rw [eq] at eu
    have one : (1:ℝ) • axis K a t = c • axis K a t := by simpa [axis] using! eu
    exact (not_lt_of_ge hd.2) (by linarith [smul_left_injective ℝ dn one] : 1<d)
  have rlt : par v<t := by
    by_contra e
    have eq := le_antisymm cv.2 (le_of_not_gt e)
    change K.curve (par v)-K.curve t=d • axis K a t at ev
    rw [eq,sub_self] at ev
    exact (smul_ne_zero (hc.1.trans_lt cd).ne' dn) ev.symm
  have dlt : d<1 := by
    apply lt_of_le_of_ne hd.2
    intro ed
    have eq := identify v d ev
    rw [ed,sub_self] at eq
    have same : K.curve (par v)=K.curve a := by simpa [edge] using! eq
    exact distinct_in_turn K ha le_rfl (sgt.trans sr) (rlt.trans ht.2) same
  have cpos : 0<c := by
    apply lt_of_le_of_ne hc.1
    intro e
    have eq := identify u c eu
    rw [←e] at eq
    have same : K.curve (par u)=K.curve t := by simpa [edge] using! eq
    exact distinct_in_turn K ha sgt.le (sr.trans rlt) ht.2 same.symm
  exact ⟨par u,par v,1-d,1-c,sgt,sr,rlt,sub_pos.mpr dlt,by linarith,by linarith,
    identify v d ev,identify u c eu⟩

end Trefoil.PhysicalWall
