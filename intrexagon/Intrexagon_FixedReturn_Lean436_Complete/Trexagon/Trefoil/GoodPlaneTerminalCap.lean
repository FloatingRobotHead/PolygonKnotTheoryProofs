import TrexagonCompat
import Trefoil.TwoPoleCap
import TransferGeometry

namespace Trefoil.OneHole.Extraction
open Set Metric EndpointBall
open private unit from EndpointBall
open private third_point_off_secant from TransferGeometry
noncomputable section

theorem good_plane_terminal_cap {K : AnalyticKnot} (G : GoodCut K) {a r f b : ℝ}
    (ar : a<r) (rf : r<f) (fb : f<b) (short : b<a+1)
    (ga : G.normal (K.curve a)=G.level) (gr : G.normal (K.curve r)=G.level)
    (gb : G.normal (K.curve b)=G.level)
    (order : StrictAntiOn (fun s => ‖K.curve s-K.curve b‖) (Icc f b)) :
    ∃ J : Space ≃ₜ Space,
      (∀ x, dist (K.curve f) (K.curve b)≤dist x (K.curve b) → J x=x) ∧
      EqOn J id (segment ℝ (K.curve a) (K.curve b)) ∧ EqOn J id (segment ℝ (K.curve b) (K.curve r)) ∧
      J '' (K.curve '' Icc f b)=edge (K.curve f) (K.curve b) '' Icc 0 1 := by
  let B := K.curve b
  let path (s : ℝ) := K.curve (-s)-B
  let v (s : ℝ) := K.curve s-B
  have nonzero {s : ℝ} (hs : s∈Icc a r) : v s≠0 := sub_ne_zero.mpr
    (curve_distinct_short K (hs.2.trans_lt (rf.trans fb)) (by linarith [hs.1])).symm
  have ha : a∈Icc a r := left_mem_Icc.mpr ar.le
  have hr : r∈Icc a r := right_mem_Icc.mpr ar.le
  let dir (s : ℝ) (hs : s∈Icc a r) := unit (v s) (nonzero hs)
  have avoid (s : ℝ) (hs : s∈Icc a r) (plane : G.normal (K.curve s)=G.level)
      (t : ℝ) (ht : t∈Ioc (-b) (-f)) (k : ℝ) (_ : 0<k) (eq : path t=k • (dir s hs:Space)) : False := by
    have fneg : f≤ -t := by linarith [ht.2]
    have bneg : -t<b := by linarith [ht.1]
    apply third_point_off_secant G gb plane (sub_ne_zero.mp (nonzero hs))
      (curve_distinct_short K bneg (by linarith [hs.1,hs.2])).symm
      (curve_distinct_short K (hs.2.trans_lt (rf.trans_le fneg)) (by linarith [hs.1])) (k*‖v s‖⁻¹)
    change K.curve (-t)-B=k • ‖v s‖⁻¹ • v s at eq
    rw [smul_smul] at eq
    calc K.curve (-t) = (k*‖v s‖⁻¹) • v s+B := sub_eq_iff_eq_add.mp eq
         _ = _ := by unfold v B edge; module
  have ord : StrictMonoOn (fun t => ‖path t‖) (Icc (-b) (-f)) := by
    intro x hx y hy lt
    exact order (show -y∈Icc f b from ⟨by linarith [hy.2],by linarith [hy.1]⟩)
      (show -x∈Icc f b from ⟨by linarith [hx.2],by linarith [hx.1]⟩) (neg_lt_neg lt)
  obtain ⟨U,far,fix,cap⟩ := straighten_source_arc_fixing_two_rays path (neg_lt_neg fb)
    (((K.analytic.contDiff (n:=1)).continuous.comp continuous_neg).sub continuous_const)
    (by simp [path,B]) ord (dir a ha) (dir r hr) (by
      intro p hp; rcases hp with h|h
      · exact (show p=dir a ha from h) ▸ avoid a ha ga
      · exact (show p=dir r hr from h) ▸ avoid r hr gr)
  let J := ((Homeomorph.subRight B).trans U).trans (Homeomorph.addRight B)
  have act (x : Space) : J x=U (x-B)+B := rfl
  have side (s : ℝ) (hs : s∈Icc a r) (hd : dir s hs∈({dir a ha,dir r hr} : Set UnitDir)) :
      EqOn J id (segment ℝ B (K.curve s)) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (segment_eq_image ℝ B (K.curve s)).le hx
    have mul : (u*‖v s‖) • (dir s hs:Space)=u • v s := by
      change _ • ‖v s‖⁻¹ • v s=_; rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzero hs)),mul_one]
    have edge' : edge B (K.curve s) u=u • v s+B := by unfold edge v; module
    have fixed := fix _ hd (u*‖v s‖) (mul_nonneg hu.1 (norm_nonneg _))
    rw [mul] at fixed
    change J (edge B (K.curve s) u)=edge B (K.curve s) u
    rw [act,edge',add_sub_cancel_right,fixed]
  have edgeCap (u : ℝ) : edge 0 (path (-f)) u+B=edge (K.curve f) B (1-u) := by
    simp only [path,neg_neg,edge,smul_zero,zero_add]; module
  refine ⟨J,?_,by rw [segment_symm ℝ (K.curve a) (K.curve b)]; exact side a ha (by simp),side r hr (by simp),?_⟩
  · intro x hx; rw [act,far,sub_add_cancel]; simpa [path,B,dist_eq_norm] using! hx
  · ext x; constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
      have h : -s∈Icc (-b) (-f) := ⟨neg_le_neg hs.2,neg_le_neg hs.1⟩
      obtain ⟨u,hu,eq⟩ := cap.le (mem_image_of_mem U (mem_image_of_mem path h))
      refine ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
      rw [←edgeCap,eq,act]; simp [path]
    · rintro ⟨u,hu,rfl⟩
      have h : 1-u∈Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
      obtain ⟨_,⟨s,hs,rfl⟩,eq⟩ := cap.ge (mem_image_of_mem (edge 0 (path (-f))) h)
      refine ⟨_,⟨-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl⟩,?_⟩
      exact (congrArg (·+B) eq).trans (by simpa using! edgeCap (1-u))

end
end Trefoil.OneHole.Extraction
