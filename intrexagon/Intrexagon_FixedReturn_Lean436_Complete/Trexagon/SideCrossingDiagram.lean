import TrexagonCompat
import SixSourceResolutions

namespace Trefoil.OneHole.Extraction
open Set

theorem strict_interior_triangle_weights {P B R Q : Space} (inside : Q∈triangleDisk P B R)
    (off : Q∉triangleRim P B R) :
    ∃ β γ : ℝ, 0<β ∧ 0<γ ∧ β+γ<1 ∧ Q=P+β • (B-P)+γ • (R-P) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := inside
  have v0 : (v:ℝ)≠0 := by intro e; apply off; exact Or.inl (.inl ⟨u,by simp [e,edge]⟩)
  have v1 : (v:ℝ)≠1 := by intro e; apply off; exact Or.inr ⟨1,by simp [e,edge]⟩
  have u0 : (u:ℝ)≠0 := by intro e; apply off; exact Or.inl (.inr ⟨v,by simp [e,edge]⟩)
  have u1 : (u:ℝ)≠1 := by intro e; apply off; exact Or.inr ⟨v,by simp [e,edge]⟩
  have vp := lt_of_le_of_ne v.property.1 v0.symm
  have vu := lt_of_le_of_ne v.property.2 v1
  have up := lt_of_le_of_ne u.property.1 u0.symm
  have uu := lt_of_le_of_ne u.property.2 u1
  exact ⟨(1-v)*u,v,mul_pos (sub_pos.mpr vu) up,vp,by nlinarith [mul_pos (sub_pos.mpr vu) (sub_pos.mpr uu)],
    by unfold edge; module⟩

private theorem arm_cross {A B R Q P : Space} {w β γ : ℝ} (hw : w∈Ioo (0:ℝ) 1)
    (bp : 0<β) (gp : 0<γ) (sum : β+γ<1)
    (p : P=edge A B w) (q : Q=P+β • (B-P)+γ • (R-P)) :
    ∃ u∈Ioo (0:ℝ) 1, ∃ z∈Ioo (0:ℝ) 1, edge A Q u=edge P R z := by
  let d := w+(1-w)*β
  have dw : w<d := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hw.2) bp)
  have dp := hw.1.trans dw
  let u := w/d
  have up : 0<u := div_pos hw.1 dp
  have uu : u<1 := (div_lt_one dp).mpr dw
  have ud : u*d=w := div_mul_cancel₀ _ dp.ne'
  refine ⟨u,⟨up,uu⟩,u*γ,⟨mul_pos up gp,by nlinarith [mul_pos (sub_pos.mpr uu) gp]⟩,?_⟩
  have eq : u*(w+(1-w)*β)-w=0 := sub_eq_zero.mpr ud
  apply sub_eq_zero.mp
  calc
    edge A Q u-edge P R (u*γ) = (u*(w+(1-w)*β)-w) • (B-A) := by rw [q,p]; unfold edge; module
    _ = 0 := by rw [eq,zero_smul]

theorem side_projected_crossings {A X Y L R B P : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (p₁ : P=edge L R v) (p₂ : P=edge A B w)
    (pierce : SingleDiskPiercing (seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L)
      (triangleRim P B R) (triangleDisk P B R) X Y) :
    ∃ (N : Space →L[ℝ] ℝ) (c : ℝ) (project : Space → Space) (Q : Space),
      (∀ U, N U=c → project U=U) ∧
      (∀ U V t, project (edge U V t)=edge (project U) (project V) t) ∧
      (∀ U, N (project U)=c) ∧ project X=Q ∧ project Y=Q ∧
      ∃ u∈Ioo (0:ℝ) 1, ∃ z∈Ioo (0:ℝ) 1, ∃ u'∈Ioo (0:ℝ) 1, ∃ z'∈Ioo (0:ℝ) 1,
        project (edge A X u)=edge P R z ∧ project (edge L Y u')=edge P B z' ∧
        (N (edge A X u)-c)*(N (edge L Y u')-c)<0 := by
  obtain ⟨k,hk,inter,clear,N,c,sign,plane⟩ := pierce
  let Q := edge X Y k
  have both : Q∈(seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L) ∩ triangleDisk P B R := inter ▸ mem_singleton _
  have qh := plane Q both.2
  obtain ⟨β,γ,bp,gp,sum,weights⟩ := strict_interior_triangle_weights both.2 (Set.disjoint_left.mp clear both.1)
  have Hp : N P=c := plane _ ⟨(0,0),by simp [edge]⟩
  have Hb : N B=c := plane _ ⟨(1,0),by simp [edge]⟩
  have Hr : N R=c := plane _ ⟨(0,1),by simp [edge]⟩
  have H (U V : Space) (t : ℝ) : N (edge U V t)=(1-t)*N U+t*N V := by simp [edge]
  have flat {U V : Space} {t : ℝ} (ht : t<1) (e : P=edge U V t) (eq : N V=c) : N U=c := by
    have h := Hp; rw [e,H,eq] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (1-t)*(N U-c)=0 by linarith)).resolve_left (sub_pos.mpr ht).ne')
  have Ha := flat hw.2 p₂ Hb
  have Hl := flat hv.2 p₁ Hr
  let D := Y-X
  have den : N D≠0 := by
    intro zero; have h : N Y=N X := sub_eq_zero.mp (by simpa [D] using! zero)
    rw [h] at sign; nlinarith [sq_nonneg (N X-c)]
  let project (U : Space) := U-((N U-c)/N D) • D
  have fixP (U : Space) (h : N U=c) : project U=U := by simp [project,h]
  have affine (U V : Space) (t : ℝ) : project (edge U V t)=edge (project U) (project V) t := by
    dsimp [project]; rw [H]; unfold edge; module
  have into (U : Space) : N (project U)=c := by
    dsimp [project]; rw [map_sub,map_smul]; change N U-((N U-c)/N D)*N D=c
    rw [div_mul_cancel₀ _ den]; ring
  have qeq : X+k • D=Q := by dsimp [Q,D,edge]; module
  have nd : N X+k*N D=c := by simpa [map_add,map_smul] using! (congrArg N qeq).trans qh
  have px : project X=Q := by
    have e : (N X-c)/N D= -k := (div_eq_iff den).mpr (by linarith)
    change X-((N X-c)/N D) • D=Q
    rw [e,neg_smul,sub_neg_eq_add,qeq]
  have py : project Y=Q := by
    have h : N D=N Y-N X := by simp [D]
    have e : (N Y-c)/N D=1-k := (div_eq_iff den).mpr (by rw [sub_mul,one_mul]; linarith)
    change Y-((N Y-c)/N D) • D=Q
    rw [e,←qeq]; dsimp [D]; module
  obtain ⟨u,hu,z,hz,c₁⟩ := arm_cross hw bp gp sum p₂ weights
  have swapped : Q=P+γ • (R-P)+β • (B-P) := by rw [weights]; abel
  obtain ⟨u',hu',z',hz',c₂⟩ := arm_cross hv gp bp (by linarith) p₁ swapped
  refine ⟨N,c,project,Q,fixP,affine,into,px,py,u,hu,z,hz,u',hu',z',hz',?_,?_,?_⟩
  · rwa [affine,px,fixP A Ha]
  · rwa [affine,py,fixP L Hl]
  · rw [H,H,Ha,Hl]
    calc
      _ = (u*u')*((N X-c)*(N Y-c)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos hu.1 hu'.1) sign

end Trefoil.OneHole.Extraction
