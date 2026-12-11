import TrexagonCompat
import CapPairTransport
import AxisPreservingReturn

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private crossing_side_form triangle_level_nonpos profile_level_positive from CapPairTransport

theorem asymmetric_cap_pair_transport_preserving_return (A B P Q X velocity : Space) {w v α β γ δ h : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    (ha : α∈Ioo (0:ℝ) 1) (hb : β∈Ioo (0:ℝ) 1)
    (hc : γ∈Ioo (0:ℝ) 1) (hd : δ∈Ioo (0:ℝ) 1)
    (hp : 0<h) (smallL : h≤min α β) (smallR : h≤min γ δ)
    {R : Set Space} (closed : IsClosed R)
    (clearL : Disjoint (capTriangle X A P α β) R)
    (clearR : Disjoint (capTriangle X B Q γ δ) R) :
    ∃ ε>0, ∃ H : Space ≃ₜ Space,
      (∀ x∈R, H x=x) ∧ (∀ x∈closedBall X ε,H x=x) ∧
      H '' (asymmetricCorner X A P α β '' Icc (-1:ℝ) 1)=
        cornerArc X A P h '' Icc (-1:ℝ) 1 ∧
      H '' (asymmetricCorner X B Q γ δ '' Icc (-1:ℝ) 1)=
        cornerArc X B Q h '' Icc (-1:ℝ) 1 ∧
      H '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1 := by
  let L := asymmetricCorner X A P α β '' Icc (-1:ℝ) 1
  let T := asymmetricCorner X B Q γ δ '' Icc (-1:ℝ) 1
  let L' := cornerArc X A P h '' Icc (-1:ℝ) 1
  let T' := cornerArc X B Q h '' Icc (-1:ℝ) 1
  obtain ⟨N,na,np,nb,nq⟩ := crossing_side_form A B P Q X velocity hw hv atR atC ind
  have closedT : IsClosed T := by
    apply IsCompact.isClosed
    apply isCompact_Icc.image
    change Continuous (fun x : ℝ => asymmetricCorner X B Q γ δ x)
    unfold asymmetricCorner
    fun_prop
  have closedL : IsClosed L' := by
    apply IsCompact.isClosed
    apply isCompact_Icc.image
    change Continuous (fun x : ℝ => cornerArc X A P h x)
    unfold cornerArc
    fun_prop
  have leftClear : Disjoint (capTriangle X A P α β) T := by
    apply Set.disjoint_left.mpr
    rintro _ inside ⟨x,_,rfl⟩
    have low := triangle_level_nonpos N na.le np.le inside
    have high := profile_level_positive N nb nq (le_max_left ..) (capProfile_pos hc.1 hd.1 x)
    exact (not_lt_of_ge low) high
  have rightClear : Disjoint (capTriangle X B Q γ δ) L' := by
    apply Set.disjoint_left.mpr
    rintro _ inside ⟨x,_,rfl⟩
    have low := triangle_level_nonpos (-N) (by simpa using! nb.le) (by simpa using! nq.le) inside
    have high := profile_level_positive (-N) (by simpa using! na) (by simpa using! np)
      (le_max_left |x| h) (hp.trans_le (le_max_right |x| h))
    exact (not_lt_of_ge low) high
  obtain ⟨il,ir⟩ := corner_directions_independent A B P Q X velocity hw hv atR atC ind
  obtain ⟨εF,εFp,F,fixF,gapF,atFA,_,sendF,lineF,_⟩ := asymmetric_cap_transport_preserving_axes ha hb hp smallL il
    (closed.union closedT) (disjoint_union_right.mpr ⟨clearL,leftClear⟩)
  obtain ⟨εG,εGp,G,fixG,gapG,atGB,_,sendG,lineG,_⟩ := asymmetric_cap_transport_preserving_axes hc hd hp smallR ir
    (closed.union closedL) (disjoint_union_right.mpr ⟨clearR,rightClear⟩)
  let H := F.trans G
  have fixedL : G '' L'=L' := by
    simpa using! (image_congr (g:=id) (fun x hx => fixG x (Or.inr hx)) : G '' L'=id '' L')
  have fixedT : F '' T=T := by
    simpa using! (image_congr (g:=id) (fun x hx => fixF x (Or.inr hx)) : F '' T=id '' T)
  have h1 : h≤1 := (smallL.trans (min_le_left α β)).trans ha.2.le
  have Aleft : A∈L' := ⟨-1,by norm_num,(corner_endpoints X A P h1).1⟩
  have Bright : B∈T := by
    refine ⟨-1,by norm_num,?_⟩
    rw [asymmetricCorner_left hc.1 hd.1 (by linarith [hc.2])]
    simp [edge]
  obtain ⟨p,_,pa,_,_,_⟩ := corner_coordinate_projections X A P velocity il
  obtain ⟨q,_,qb,_,_,_⟩ := corner_coordinate_projections X B Q velocity ir
  have wholeF := whole_return_fixed_of_axis F A B X p hw.1 atR pa
    (gapF X (mem_closedBall_self εFp.le)) atFA (fixF B (Or.inr Bright)) lineF
  have atReverse : X=edge B A (1-w) := by rw [atR];unfold edge;module
  have wholeG := whole_return_fixed_of_axis G B A X q (by linarith [hw.2]) atReverse qb
    (gapG X (mem_closedBall_self εGp.le)) atGB (fixG A (Or.inr Aleft)) lineG
  rw [reversed_edge_image B A] at wholeG
  refine ⟨min εF εG,lt_min εFp εGp,H,?_,?_,?_,?_,?_⟩
  · intro x hx
    change G (F x)=x
    rw [fixF x (Or.inl hx),fixG x (Or.inl hx)]
  · intro x hx
    change G (F x)=x
    rw [gapF x (closedBall_subset_closedBall (min_le_left ..) hx),
      gapG x (closedBall_subset_closedBall (min_le_right ..) hx)]
  · change (G ∘ F) '' L=L'
    rw [image_comp,sendF,fixedL]
  · change (G ∘ F) '' T=T'
    rw [image_comp,fixedT,sendG]
  · change (G ∘ F) '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1
    rw [image_comp,wholeF,wholeG]

end
end Trefoil.Tangle
