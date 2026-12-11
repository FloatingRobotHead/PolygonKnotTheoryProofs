import TrexagonCompat
import CapPairTransport
import AsymmetricCapGap

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private crossing_side_form triangle_level_nonpos profile_level_positive from CapPairTransport

theorem asymmetric_cap_pair_transport_fixing_gap (A B P Q X velocity : Space) {w v α β γ δ h : ℝ}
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
        cornerArc X B Q h '' Icc (-1:ℝ) 1 := by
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
  obtain ⟨εF,εFp,F,_,_,_,fixF,sendF⟩ := asymmetric_cap_isotopy_fixing_gap ha hb hp smallL il
    (closed.union closedT) (disjoint_union_right.mpr ⟨clearL,leftClear⟩)
  obtain ⟨εG,εGp,G,_,_,_,fixG,sendG⟩ := asymmetric_cap_isotopy_fixing_gap hc hd hp smallR ir
    (closed.union closedL) (disjoint_union_right.mpr ⟨clearR,rightClear⟩)
  let H := (F 1).trans (G 1)
  have fixedL : G 1 '' L'=L' := by
    simpa using! (image_congr (g:=id) (fun x hx => fixG 1 x (Or.inl (Or.inr hx))) : G 1 '' L'=id '' L')
  have fixedT : F 1 '' T=T := by
    simpa using! (image_congr (g:=id) (fun x hx => fixF 1 x (Or.inl (Or.inr hx))) : F 1 '' T=id '' T)
  refine ⟨min εF εG,lt_min εFp εGp,H,?_,?_,?_,?_⟩
  · intro x hx
    change G 1 (F 1 x)=x
    rw [fixF 1 x (Or.inl (Or.inl hx)),fixG 1 x (Or.inl (Or.inl hx))]
  · intro x hx
    change G 1 (F 1 x)=x
    rw [fixF 1 x (Or.inr (closedBall_subset_closedBall (min_le_left ..) hx)),
      fixG 1 x (Or.inr (closedBall_subset_closedBall (min_le_right ..) hx))]
  · change (G 1 ∘ F 1) '' L=L'
    rw [image_comp,sendF,fixedL]
  · change (G 1 ∘ F 1) '' T=T'
    rw [image_comp,fixedT,sendG]

end
end Trefoil.Tangle
