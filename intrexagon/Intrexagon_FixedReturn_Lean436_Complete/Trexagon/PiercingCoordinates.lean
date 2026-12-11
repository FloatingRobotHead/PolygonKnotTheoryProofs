import TrexagonCompat
import GoodPlaneExtraction

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section
set_option maxHeartbeats 750000

private abbrev V := Fin 3 → ℝ

private theorem frame (B A R U : Space) (ind : LinearIndependent ℝ ![A-B,R-B,U-B]) :
    ∃ (T : Space ≃ᵃ[ℝ] V) (C : Space ≃ₗ[ℝ] V),
      (∀ X, T X=C (X-B)) ∧ T B=0 ∧ T A=![1,0,0] ∧ T R=![0,1,0] ∧ T U=![0,0,1] := by
  let M := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (M : Fin 3 → Space)=![A-B,R-B,U-B] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let C := M.equivFun
  let T := ((AffineEquiv.vaddConst ℝ B).symm).trans C.toAffineEquiv
  have col (i j : Fin 3) : C ((![A-B,R-B,U-B] : Fin 3 → Space) i) j=if i=j then 1 else 0 := by
    rw [←bv]; exact M.equivFun_self i j
  refine ⟨T,C,fun _ => rfl,show C (B-B)=0 by simp,?_,?_,?_⟩
  · ext j; change C (A-B) j=_; exact (col 0 j).trans (by fin_cases j <;> rfl)
  · ext j; change C (R-B) j=_; exact (col 1 j).trans (by fin_cases j <;> rfl)
  · ext j; change C (U-B) j=_; exact (col 2 j).trans (by fin_cases j <;> rfl)

private theorem map_edge {T : Space ≃ᵃ[ℝ] V} {C : Space ≃ₗ[ℝ] V} {B : Space}
    (eq : ∀ X,T X=C (X-B)) (X Y : Space) (u : ℝ) :
    T (edge X Y u)=(1-u) • T X+u • T Y := by
  simp only [eq,←map_smul,←map_add]; congr 1; unfold edge; module

private theorem map_triangle {T : Space ≃ᵃ[ℝ] V} {C : Space ≃ₗ[ℝ] V} {B : Space}
    (eq : ∀ X,T X=C (X-B)) (X Y Z : Space) (α β γ : ℝ) (sum : α+β+γ=1) :
    T (α • X+β • Y+γ • Z)=α • T X+β • T Y+γ • T Z := by
  simp only [eq,←map_smul,←map_add]; congr 1
  have h : B=(α+β+γ) • B := by rw [sum,one_smul]
  nth_rw 1 [h]; module

private theorem diagonal_coords {T : Space ≃ᵃ[ℝ] V} {C : Space ≃ₗ[ℝ] V} {B A R L P : Space}
    (eq : ∀ X,T X=C (X-B)) (b : T B=0) (a : T A=![1,0,0]) (r : T R=![0,1,0])
    {w v : ℝ} (hv : v<1) (p₁ : P=edge L R v) (p₂ : P=edge A B w) :
    T P=![1-w,0,0] ∧ T L=![(1-w)/(1-v),-v/(1-v),0] := by
  have cp : T P=![1-w,0,0] := by
    rw [p₂,map_edge eq,a,b]; funext i; fin_cases i <;> simp
  refine ⟨cp,?_⟩
  have h := congrArg T p₁
  rw [cp,map_edge eq,r] at h
  funext i
  have k := congrFun h i
  have nonzero : 1-v≠0 := sub_ne_zero.mpr hv.ne'
  fin_cases i <;> (try simp [nonzero] at k) <;> (try simp) <;> (try field_simp [sub_ne_zero.mpr hv.ne']) <;> nlinarith

theorem side_piercing_coordinates_at_marks {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (base : LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b])
    {x y k α β γ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (total : α+β+γ=1)
    (hit : edge (K.curve x) (K.curve y) k=α • P+β • K.curve b+γ • K.curve r)
    (N : Space →L[ℝ] ℝ) (nX : N (K.curve x-P)≠0) (nB : N (K.curve b-P)=0)
    (nR : N (K.curve r-P)=0) : ∃ T : Space ≃ᵃ[ℝ] (Fin 3 → ℝ),
      T (K.curve b)=0 ∧ T (K.curve a)=![1,0,0] ∧ T (K.curve r)=![0,1,0] ∧
      T (K.curve x)=![0,0,1] ∧ T (K.curve l)=![(1-w)/(1-v),-v/(1-v),0] ∧
      T (K.curve y)=![α*(1-w)/k,γ/k,-(1-k)/k] := by
  have bP : K.curve b-P= (-(1-w)) • (K.curve a-K.curve b) := by rw [pa]; unfold edge; module
  have a0 : N (K.curve a-K.curve b)=0 := by
    rw [bP,map_smul,smul_eq_mul] at nB
    exact (mul_eq_zero.mp nB).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hw.2.ne'))
  have translate (Z : Space) : N (Z-K.curve b)=N (Z-P) := by
    rw [show Z-K.curve b=(Z-P)-(K.curve b-P) by abel,map_sub,nB,sub_zero]
  have ind : LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve x-K.curve b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h i
    simp only [Fin.sum_univ_three] at h
    change g 0 • (K.curve a-K.curve b) + g 1 • (K.curve r-K.curve b) + g 2 • (K.curve x-K.curve b)=0 at h
    have nz := congrArg N h
    simp only [map_add,map_smul,a0,translate (K.curve r),nR,mul_zero,smul_zero,zero_add,map_zero,smul_eq_mul] at nz
    have nzX : N (K.curve x-K.curve b)≠0 := by rwa [translate]
    have z := (mul_eq_zero.mp nz).resolve_right nzX
    rw [z,zero_smul,add_zero] at h
    have zero := Fintype.linearIndependent_iff.mp base ![g 0,g 1] (by simpa [Fin.sum_univ_two] using! h)
    fin_cases i
    · exact zero 0
    · exact zero 1
    · exact z
  obtain ⟨T,C,eq,b0,a0',r0,x0⟩ := frame _ _ _ _ ind
  obtain ⟨p0,l0⟩ := diagonal_coords eq b0 a0' r0 hv.2 pl pa
  refine ⟨T,b0,a0',r0,x0,l0,?_⟩
  have h := congrArg T hit
  rw [map_edge eq,map_triangle eq _ _ _ _ _ _ total,x0,p0,b0,r0] at h
  funext i
  have co := congrFun h i
  fin_cases i <;> (try simp at co) <;> (try simp) <;> field_simp [hk.1.ne'] <;> nlinarith

theorem side_piercing_coordinates {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (base : LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b])
    (side : SideSix K a l r b P) :
    ∃ x y, a<x ∧ x<y ∧ y<l ∧ ∃ k∈Ioo (0:ℝ) 1, ∃ α β γ : ℝ,
      0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧ ∃ T : Space ≃ᵃ[ℝ] (Fin 3 → ℝ),
      T (K.curve b)=0 ∧ T (K.curve a)=![1,0,0] ∧ T (K.curve r)=![0,1,0] ∧
      T (K.curve x)=![0,0,1] ∧ T (K.curve l)=![(1-w)/(1-v),-v/(1-v),0] ∧
      T (K.curve y)=![α*(1-w)/k,γ/k,-(1-k)/k] := by
  obtain ⟨x,y,ax,xy,yl,k,hk,α,β,γ,ap,bp,gp,total,hit,N,_,nB,nR,unique⟩ := side
  have nX : N (K.curve x-P)≠0 := by
    intro z; exact hk.1.ne ((unique 0).mp (by simpa [edge] using! z))
  obtain ⟨T,ht⟩ := side_piercing_coordinates_at_marks hv hw pl pa base hk total hit N nX nB nR
  exact ⟨x,y,ax,xy,yl,k,hk,α,β,γ,ap,bp,gp,total,T,ht⟩

theorem curved_piercing_coordinates {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (curved : CurvedSix K a l r b) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1, ∃ ε∈Ioo (0:ℝ) 1,
      ∃ T : Space ≃ᵃ[ℝ] (Fin 3 → ℝ), T (K.curve b)=0 ∧ T (K.curve a)=![1,0,0] ∧
      T (K.curve r)=![0,1,0] ∧ T (K.curve f)=![0,0,1] ∧
      T (K.curve l)=![(1-w)/(1-v),-v/(1-v),0] ∧
      T (K.curve s)=![-(1-z)/z,(ε/2)/z,(1-ε)/z] := by
  obtain ⟨s,hs,f,hf,z,hz,ε,he,hit,ind,_⟩ := curved
  obtain ⟨T,C,eq,b0,a0,r0,f0⟩ := frame _ _ _ _ ind
  obtain ⟨_,l0⟩ := diagonal_coords eq b0 a0 r0 hv.2 pl pa
  refine ⟨s,hs,f,hf,z,hz,ε,he,T,b0,a0,r0,f0,l0,?_⟩
  have h := congrArg T hit
  rw [map_edge eq,map_triangle eq _ _ _ _ _ _ (by ring),a0,b0,r0,f0] at h
  funext i
  have co := congrFun h i
  fin_cases i <;> (try simp at co) <;> (try simp) <;> field_simp [hz.1.ne'] <;> nlinarith

theorem normal_forms_of_good_cut {K : AnalyticKnot} {a l r b : ℝ} (np : ¬LiesInPlane K)
    (quad : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, ∃ T : Space ≃ᵃ[ℝ] (Fin 3 → ℝ),
      T (K.curve b)=0 ∧ T (K.curve a)=![1,0,0] ∧ T (K.curve r)=![0,1,0] ∧
      T (K.curve l)=![(1-w)/(1-v),-v/(1-v),0] ∧
      ((∃ x y, a<x ∧ x<y ∧ y<l ∧ ∃ k∈Ioo (0:ℝ) 1, ∃ α β γ : ℝ,
        0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧
        T (K.curve x)=![0,0,1] ∧ T (K.curve y)=![α*(1-w)/k,γ/k,-(1-k)/k]) ∨
       (∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1, ∃ ε∈Ioo (0:ℝ) 1,
        T (K.curve f)=![0,0,1] ∧ T (K.curve s)=![-(1-z)/z,(ε/2)/z,(1-ε)/z])) := by
  obtain ⟨P,⟨v,hv,w,hw,p₁,p₂⟩,side|curved⟩ := six_of_good_cut np quad G ha hr hb
  · obtain ⟨al,lr,rb,short,_⟩ := quad
    have base := G.noThree b a r hb ha hr (curve_distinct_short K (by linarith) short).symm
      (curve_distinct_short K rb (by linarith)).symm (curve_distinct_short K (al.trans lr) (by linarith))
    obtain ⟨x,y,ax,xy,yl,k,hk,α,β,γ,ap,bp,gp,total,T,tb,ta,tr,tx,tl,ty⟩ :=
      side_piercing_coordinates hv hw p₁ p₂ base side
    exact ⟨v,hv,w,hw,T,tb,ta,tr,tl,Or.inl ⟨x,y,ax,xy,yl,k,hk,α,β,γ,ap,bp,gp,total,tx,ty⟩⟩
  · obtain ⟨s,hs,f,hf,z,hz,ε,he,T,tb,ta,tr,tf,tl,ts⟩ :=
      curved_piercing_coordinates hv p₁ p₂ curved
    exact ⟨v,hv,w,hw,T,tb,ta,tr,tl,Or.inr ⟨s,hs,f,hf,z,hz,ε,he,tf,ts⟩⟩

end
end Trefoil.OneHole.Extraction
