import TrexagonCompat
import StandardTorusRadial

namespace Trefoil.Diagram.TwoStrand
open Set
noncomputable section

theorem mapPlane_on_mark {ε : ℝ} (he : 0<ε) (a b c d : Plane → ℝ) {u : Plane}
    (hu : ‖u‖=1) {x y : ℝ} (xp : 0<x) (mark : rayMap (a u) (b u) (c u) (d u) x=y) :
    mapPlane ε a b c d ((ε+x) • u)=(ε+y) • u := by
  have rp : 0<ε+x := by linarith
  have nr : ‖(ε+x) • u‖=ε+x := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,hu,mul_one]
  have mx : max ε (ε+x)=ε+x := max_eq_right (by linarith)
  have dir : direction ε ((ε+x) • u)=u := by
    simp [direction,nr,mx,smul_smul,rp.ne']
  unfold mapPlane
  simp only [dir,nr,mx,liftRadius,add_sub_cancel_left,max_eq_right xp.le,mark,smul_smul]
  rw [div_mul_cancel₀ _ rp.ne']

theorem mapPlane_marks {ε : ℝ} (he : 0<ε) (a b c d : Plane → ℝ) {u : Plane}
    (hu : ‖u‖=1) (ha : 0<a u) (ab : a u≤b u) (same : a u=b u → c u=d u) :
    mapPlane ε a b c d ((ε+a u) • u)=(ε+c u) • u ∧
    mapPlane ε a b c d ((ε+b u) • u)=(ε+d u) • u :=
  ⟨mapPlane_on_mark he a b c d hu ha (rayMap_marks ha ab same).1,
   mapPlane_on_mark he a b c d hu (ha.trans_le ab) (rayMap_marks ha ab same).2⟩

end
end Trefoil.Diagram.TwoStrand
