import TrexagonCompat
import Trefoil.SimpleProjection
import Trefoil.Planarity

namespace Trefoil
open Set
private noncomputable def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem nonzero_axis (N : Space →L[ℝ] ℝ) (nonzero : N≠0) : ∃ j, N (axis j)≠0 := by
  by_contra! all
  apply nonzero
  ext x
  have expand : x=x 0 • axis 0+x 1 • axis 1+x 2 • axis 2 := by
    ext i;fin_cases i <;> simp [axis,PiLp.single_apply]
  have H := congrArg N expand
  simpa only [map_add,map_smul,all,smul_zero,add_zero] using! H

private theorem simple_of_plane (K : AnalyticKnot) (N : Space →L[ℝ] ℝ) (ne : N (axis 0)≠0)
    (flat : ∀ s, N (K.curve s)=N (K.curve 0)) : IsUnknot (range K.curve) := by
  apply Planar.simple_projection_unknot K
  intro s t eq
  have y := congrArg Complex.re eq
  have z := congrArg Complex.im eq
  simp only [Planar.side_re,Planar.side_im] at y z
  let h := K.curve s 0-K.curve t 0
  have diff : K.curve s-K.curve t=h • axis 0 := by
    ext i;fin_cases i <;> simp [axis,PiLp.single_apply,h,y,z]
  have proj := congrArg N diff
  rw [map_sub,map_smul,flat s,flat t,sub_self] at proj
  have zero : h=0 := (mul_eq_zero.mp proj.symm).resolve_right ne
  exact sub_eq_zero.mp (by rw [diff,zero,zero_smul])

theorem planar_unknot (K : AnalyticKnot) (planar : LiesInPlane K) : IsUnknot (range K.curve) := by
  obtain ⟨N,nonzero,flat⟩ := planar
  by_cases ne : N (axis 0)≠0
  · exact simple_of_plane K N ne flat
  have zero := not_ne_iff.mp ne
  obtain ⟨j,nj⟩ := nonzero_axis N nonzero
  have j0 : j≠0 := by intro eq;exact nj (eq ▸ zero)
  let T := Cap.skew j 0 1
  let U := Cap.skew j 0 (-1)
  have undo (x : Space) : U (T x)=x := by
    ext i;by_cases e : j=i
    · subst i;simp [U,T,Cap.skew_apply,j0]
    · simp [U,T,Cap.skew_apply,e]
  have E : U (axis 0)=axis 0-axis j := by
    ext i;by_cases e : j=i <;> simp [U,Cap.skew_apply,axis,PiLp.single_apply,e,Ne.symm,sub_eq_add_neg]
  let M := N.comp U
  have hM : M (axis 0)≠0 := by change N (U (axis 0))≠0;rw [E,map_sub,zero,zero_sub];exact neg_ne_zero.mpr nj
  let J := Cap.reframe K j 0 j0 1
  have hJ := simple_of_plane J M hM (fun s => by
    change N (U (T (K.curve s)))=N (U (T (K.curve 0)));rw [undo,undo,flat s])
  have H := Cap.skew_motion j 0 j0 1 (range K.curve)
  rw [←range_comp] at H
  exact H.trans hJ

theorem nonplanar_of_knotted (K : AnalyticKnot) (knotted : ¬ IsUnknot (range K.curve)) :
    ¬ LiesInPlane K :=
  fun planar => knotted (planar_unknot K planar)

end Trefoil
