import TrexagonCompat
import GoodPlaneExtraction

namespace Trefoil.OneHole.Extraction
open Set

theorem curved_projected_apexes {K : AnalyticKnot} {a l r b δ : ℝ}
    (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (dp : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) {η : ℝ} (ep : 0<η) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1, ∃ ε∈Ioo (0:ℝ) 1,
      CurvedGeometryAt K a l r b s f z ε ∧
      ∃ (project : Space → Space) (d : ℝ), d∈Ioo (0:ℝ) η ∧
        (∀ U, G.normal U=G.level → project U=U) ∧
        (∀ U V t, project (edge U V t)=edge (project U) (project V) t) ∧
        (∀ U, G.normal (project U)=G.level) ∧
        project (K.curve s)=project (K.curve f) ∧
        project (K.curve f)=K.curve a-d • (edge (K.curve b) (K.curve r) (1/2)-K.curve a) := by
  rcases curved_six_small_or_coplanar ep pair dp hits with ⟨s,hs,f,hf,z,hz,ε,he,small,data⟩|bad
  · refine ⟨s,hs,f,hf,z,hz,ε,he,data,?_⟩
    let A := K.curve a
    let E := K.curve s
    let F := K.curve f
    let B := K.curve b
    let R := K.curve r
    let M := edge B R (1/2)
    let N := G.normal
    let c := G.level
    have hm : N M=c := by dsimp [N,M,edge,B,R,c]; simp [hb,hr]; ring
    have nf : N F≠c := by
      intro flat
      let basis := basisOfLinearIndependentOfCardEqFinrank data.2.1
        (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
      have bv := coe_basisOfLinearIndependentOfCardEqFinrank data.2.1
        (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
      have kills (i : Fin 3) : N (basis i)=0 := by
        rw [show basis i=(![A-B,R-B,F-B] : Fin 3 → Space) i from congrFun bv i]
        fin_cases i <;> dsimp [N,A,B,R,F] at * <;> simp [ha,hb,hr,flat,c] at *
      have rep := basis.sum_repr (deriv K.curve a)
      apply G.transverse a ha
      change N (deriv K.curve a)=0
      rw [←rep,map_sum]; simp only [map_smul,kills,smul_zero,Finset.sum_const_zero]
    have hit : edge A E z=edge F M ε := by
      rw [show edge A E z=(ε/2) • B+(ε/2) • R+(1-ε) • F from data.1]
      unfold M edge; module
    have scale : 0<1-z-ε := pos_of_mul_pos_right (he.1.trans small) ep.le
    let D := E-F
    have den : N D≠0 := by
      intro zero
      have equal : N E=N F := sub_eq_zero.mp (by simpa [D] using! zero)
      have val := congrArg N hit
      simp only [edge,map_add,map_smul,smul_eq_mul,hm,show N A=c from ha,equal] at val
      apply nf; apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (1-z-ε)*(N F-c)=0 by linarith only [val])).resolve_left scale.ne'
    let project (U : Space) := U-((N U-c)/N D) • D
    have fixes (U : Space) (h : N U=c) : project U=U := by simp [project,h]
    have affine (U V : Space) (t : ℝ) : project (edge U V t)=edge (project U) (project V) t := by
      dsimp [project,edge]; simp only [map_add,map_smul,smul_eq_mul]; module
    have into (U : Space) : N (project U)=c := by
      dsimp [project]; rw [map_sub,map_smul]; change N U-((N U-c)/N D)*N D=c
      rw [div_mul_cancel₀ _ den]; ring
    have same : project E=project F := by
      have diff : ((N E-c)/N D)-((N F-c)/N D)=1 := by
        rw [←sub_div,sub_sub_sub_cancel_right,←map_sub]; exact div_self den
      have e : (N E-c)/N D=(N F-c)/N D+1 := by linarith
      change E-((N E-c)/N D) • D=F-((N F-c)/N D) • D
      rw [e]; dsimp [D]; module
    let d := ε/(1-z-ε)
    refine ⟨project,d,⟨div_pos he.1 scale,(div_lt_iff₀ scale).mpr small⟩,fixes,affine,into,same,?_⟩
    have projHit := congrArg project hit
    rw [affine,affine,fixes A ha,fixes M hm,same] at projHit
    have mult : (1-z-ε) • (project F-A) = -ε • (M-A) := by
      calc
        _ = -ε • (M-A)+(edge (project F) M ε-edge A (project F) z) := by unfold edge; module
        _ = _ := by rw [projHit,sub_self,add_zero]
    have unit : (1-z-ε)⁻¹*(1-z-ε)=1 := inv_mul_cancel₀ scale.ne'
    have out := congrArg ((1-z-ε)⁻¹ • ·) mult
    try dsimp only at out
    rw [smul_smul,unit,one_smul,smul_smul] at out
    change project F=A-d • (M-A)
    rw [show (1-z-ε)⁻¹* -ε= -d by dsimp [d]; ring,neg_smul] at out
    rw [sub_eq_iff_eq_add.mp out]; abel
  · obtain ⟨s,hs,f,hf,z,hz,meet,dep⟩ := bad
    exact (exclude_coplanar_contact pair G ha hr hb hs hf hz meet dep).elim

theorem curved_projected_leg {A L R B P Q : Space} {v w d : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hd : d∈Ioo (0:ℝ) v)
    (p₁ : P=edge L R v) (p₂ : P=edge A B w)
    (q : Q=A-d • (edge B R (1/2)-A)) :
    ∃ t∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, edge Q B t=edge P L j := by
  let U := R-L
  let W := B-A
  let x := w+d*(1+w)/2
  let y := d*(1-v)/2
  let m := x+(1-w)
  have xp : 0<x := by dsimp [x]; exact add_pos hw.1 (div_pos (mul_pos hd.1 (by linarith [hw.1])) (by norm_num))
  have xm : x<m := lt_add_of_pos_right _ (sub_pos.mpr hw.2)
  have mp := xp.trans xm
  let t := x/m
  have tp : 0<t := div_pos xp mp
  have tu : t<1 := (div_lt_one mp).mpr xm
  have yp : 0<y := by dsimp [y]; exact div_pos (mul_pos hd.1 (sub_pos.mpr hv.2)) (by norm_num)
  have yv : y<v := by dsimp [y]; nlinarith [mul_pos hd.1 hv.1,hd.2,hv.1]
  let j := (1-t)*y/v
  have jt : j*v=(1-t)*y := div_mul_cancel₀ _ hv.1.ne'
  have tm : t*(x+(1-w))=x := div_mul_cancel₀ _ mp.ne'
  have ab : A=P-w • W := by rw [p₂]; dsimp [W,edge]; module
  have bb : B=P+(1-w) • W := by rw [p₂]; dsimp [W,edge]; module
  have rr : R=P+(1-v) • U := by rw [p₁]; dsimp [U,edge]; module
  have ll : L=P-v • U := by rw [p₁]; dsimp [U,edge]; module
  have qq : Q=P-x • W-y • U := by
    calc
      _ = A-d • (edge B R (1/2)-A) := q
      _ = _ := by
        conv_lhs => rw [ab,bb,rr]
        dsimp [x,y,edge]; module
  refine ⟨t,⟨tp,tu⟩,j,⟨div_pos (mul_pos (sub_pos.mpr tu) yp) hv.1,(div_lt_one hv.1).mpr (by nlinarith [mul_pos tp yp])⟩,?_⟩
  apply sub_eq_zero.mp
  calc
    edge Q B t-edge P L j = (t*(x+(1-w))-x) • W+(j*v-(1-t)*y) • U := by
      rw [qq,bb,ll]; unfold edge; module
    _ = 0 := by simp [tm,jt]

end Trefoil.OneHole.Extraction
