import TrexagonCompat
import AsymmetricCapIsotopy

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem capProfile_pos {α β : ℝ} (ap : 0<α) (bp : 0<β) (x : ℝ) :
    0<capProfile α β x := by
  by_cases zero : x=0
  · subst x
    have positive : 0<capLine α β 0 := by
      dsimp [capLine]
      simpa using! div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) ap) bp) (add_pos ap bp)
    exact positive.trans_le (le_max_right ..)
  · exact (abs_pos.mpr zero).trans_le (le_max_left ..)

private theorem positive_combination {m n a b : ℝ}
    (mp : 0≤m) (np : 0≤n) (sum : 0<m+n) (ap : 0<a) (bp : 0<b) :
    0<m*a+n*b := by
  rcases mp.eq_or_lt with zero|positive
  · rw [←zero,zero_mul,zero_add]
    exact mul_pos (by linarith) bp
  · exact add_pos_of_pos_of_nonneg (mul_pos positive ap) (mul_nonneg np bp.le)

private theorem profile_level_positive {X A B : Space} (N : Space →L[ℝ] ℝ)
    (a : 0<N (A-X)) (b : 0<N (B-X)) {q x : ℝ} (bound : |x|≤q) (pos : 0<q) :
    0<N ((X+((q-x)/2) • (A-X)+((q+x)/2) • (B-X))-X) := by
  have eq : (X+((q-x)/2) • (A-X)+((q+x)/2) • (B-X))-X =
      ((q-x)/2) • (A-X)+((q+x)/2) • (B-X) := by module
  rw [eq,map_add,map_smul,map_smul]
  exact positive_combination (by linarith [le_abs_self x])
    (by linarith [neg_le_abs x]) (by linarith) a b

private theorem triangle_level_nonpos {X A B : Space} {α β : ℝ}
    (N : Space →L[ℝ] ℝ) (a : N (A-X)≤0) (b : N (B-X)≤0)
    {x : Space} (hx : x∈capTriangle X A B α β) : N (x-X)≤0 := by
  obtain ⟨m,n,mp,np,_,rfl⟩ := hx
  have eq : (X+m • (A-X)+n • (B-X))-X=m • (A-X)+n • (B-X) := by module
  rw [eq,map_add,map_smul,map_smul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos mp a)
    (mul_nonpos_of_nonneg_of_nonpos np b)

private theorem crossing_side_form (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A]) :
    ∃ N : Space →L[ℝ] ℝ,
      N (A-X)<0 ∧ N (P-X)<0 ∧ 0<N (B-X) ∧ 0<N (Q-X) := by
  let vec : Fin 3 → Space := ![velocity,Q-P,B-A]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=vec := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let f (j : Fin 3) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (basis.coord j)
  have coord (i j : Fin 3) : f j (vec i)=if i=j then 1 else 0 := by
    rw [←bv]
    simp [f,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  let N := f 1+f 2
  have cut : N (Q-P)=1 := by
    change f 1 (vec 1)+f 2 (vec 1)=1
    rw [coord,coord]
    norm_num [show (1:Fin 3)≠2 by decide]
  have ret : N (B-A)=1 := by
    change f 1 (vec 2)+f 2 (vec 2)=1
    rw [coord,coord]
    norm_num [show (2:Fin 3)≠1 by decide]
  have a : A-X=(-w) • (B-A) := by rw [atR]; dsimp [edge]; module
  have b : B-X=(1-w) • (B-A) := by rw [atR]; dsimp [edge]; module
  have p : P-X=(-v) • (Q-P) := by rw [atC]; dsimp [edge]; module
  have q : Q-X=(1-v) • (Q-P) := by rw [atC]; dsimp [edge]; module
  refine ⟨N,?_,?_,?_,?_⟩ <;> simp only [a,b,p,q,map_smul,cut,ret,smul_eq_mul,mul_one] <;>
    linarith [hw.1,hw.2,hv.1,hv.2]

theorem asymmetric_cap_pair_transport (A B P Q X velocity : Space) {w v α β γ δ h : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    (ha : α∈Ioo (0:ℝ) 1) (hb : β∈Ioo (0:ℝ) 1)
    (hc : γ∈Ioo (0:ℝ) 1) (hd : δ∈Ioo (0:ℝ) 1)
    (hp : 0<h) (smallL : h≤min α β) (smallR : h≤min γ δ)
    {R : Set Space} (closed : IsClosed R)
    (clearL : Disjoint (capTriangle X A P α β) R)
    (clearR : Disjoint (capTriangle X B Q γ δ) R) :
    ∃ H : Space ≃ₜ Space,
      (∀ x∈R, H x=x) ∧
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
  obtain ⟨F,_,_,_,fixF,sendF⟩ := asymmetric_cap_isotopy ha hb hp smallL il
    (closed.union closedT) (disjoint_union_right.mpr ⟨clearL,leftClear⟩)
  obtain ⟨G,_,_,_,fixG,sendG⟩ := asymmetric_cap_isotopy hc hd hp smallR ir
    (closed.union closedL) (disjoint_union_right.mpr ⟨clearR,rightClear⟩)
  let H := (F 1).trans (G 1)
  have fixedL : G 1 '' L'=L' := by
    simpa using! (image_congr (g:=id) (fun x hx => fixG 1 x (Or.inr hx)) : G 1 '' L'=id '' L')
  have fixedT : F 1 '' T=T := by
    simpa using! (image_congr (g:=id) (fun x hx => fixF 1 x (Or.inr hx)) : F 1 '' T=id '' T)
  refine ⟨H,?_,?_,?_⟩
  · intro x hx
    change G 1 (F 1 x)=x
    rw [fixF 1 x (Or.inl hx),fixG 1 x (Or.inl hx)]
  · change (G 1 ∘ F 1) '' L=L'
    rw [image_comp,sendF,fixedL]
  · change (G 1 ∘ F 1) '' T=T'
    rw [image_comp,fixedT,sendG]

end
end Trefoil.Tangle
