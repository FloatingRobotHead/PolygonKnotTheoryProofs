import TrexagonCompat
import SideCanonicalModel

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set
noncomputable section

abbrev ScreenPlane := ℝ × ℝ

noncomputable def screenDet (d e : ScreenPlane) := d.1*e.2-d.2*e.1
private noncomputable def interp (p q : ScreenPlane) (t : ℝ) : ScreenPlane :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

noncomputable def centered (p : Space) : ℝ × ℝ := (16*p 0-1,16*p 1-1)
private noncomputable def corners : Fin 6 → ScreenPlane :=
  ![(-17,-1),(3,3),(7,3),(-1,-17),(-1,15),(15,-1)]

private theorem screen_eq (i : Fin 6) (t : Ico (0:ℝ) 1) :
    centered (polygonMap standardVertices (i,t))=interp (corners i) (corners (i+1)) t := by
  have vert (j : Fin 6) : centered (standardVertices j)=corners j := by
    fin_cases j <;> norm_num [centered,standardVertices,standardShape,vertices,corners]
  rw [←vert,←vert]
  dsimp [centered,polygonMap,edge,interp]
  apply Prod.ext <;> simp [PiLp.add_apply,PiLp.smul_apply] <;> ring

private theorem clockwise (i : Fin 6) : screenDet (corners i) (corners (i+1))<0 := by
  fin_cases i
  · change (-17 : ℝ)*(3)-(-1)*(3)<0; norm_num
  · change (3 : ℝ)*(3)-(3)*(7)<0; norm_num
  · change (7 : ℝ)*(-17)-(3)*(-1)<0; norm_num
  · change (-1 : ℝ)*(15)-(-17)*(-1)<0; norm_num
  · change (-1 : ℝ)*(-1)-(15)*(15)<0; norm_num
  · change (15 : ℝ)*(-1)-(-1)*(-17)<0; norm_num

private theorem ray_test (p q d : ScreenPlane) (cw : screenDet p q<0) :
    (∃ t∈Ico (0:ℝ) 1, ∃ z>0, interp p q t=(z*d.1,z*d.2)) ↔
    0≤screenDet d p ∧ screenDet d q<0 := by
  constructor
  · rintro ⟨t,ht,z,zp,meet⟩
    have eqp := congrArg (fun x => screenDet x p) meet
    have eqq := congrArg (fun x => screenDet x q) meet
    have e1 : z*screenDet d p=t*(-screenDet p q) := by dsimp [interp,screenDet] at *; linarith only [eqp]
    have e2 : z*screenDet d q=(1-t)*screenDet p q := by dsimp [interp,screenDet] at *; linarith only [eqq]
    refine ⟨nonneg_of_mul_nonneg_right (a:=z) ?_ zp,neg_of_mul_neg_right (a:=z) ?_ zp.le⟩
    · rw [e1]; exact mul_nonneg ht.1 (neg_pos.mpr cw).le
    · rw [e2]; exact mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) cw
  · rintro ⟨hp,hq⟩
    let den := screenDet d p-screenDet d q
    have dp : 0<den := sub_pos.mpr (hq.trans_le hp)
    have upper : screenDet d p<den := by dsimp [den]; linarith
    refine ⟨screenDet d p/den,⟨div_nonneg hp dp.le,(div_lt_one dp).mpr upper⟩,-screenDet p q/den,div_pos (neg_pos.mpr cw) dp,?_⟩
    apply Prod.ext <;> dsimp [interp] <;> field_simp [dp.ne'] <;> dsimp [den,screenDet] <;> ring

private theorem ray_unique (i : Fin 6) (d : ScreenPlane) (s t : Ico (0:ℝ) 1)
    (hs : ∃ z>0, centered (polygonMap standardVertices (i,s))=(z*d.1,z*d.2))
    (ht : ∃ z>0, centered (polygonMap standardVertices (i,t))=(z*d.1,z*d.2)) : s=t := by
  obtain ⟨z,zp,e⟩ := hs
  obtain ⟨w,wp,f⟩ := ht
  rw [screen_eq] at e f
  let p := corners i
  let q := corners (i+1)
  have sides := (ray_test p q d (clockwise i)).mp ⟨s,s.property,z,zp,e⟩
  have eq (r u : ℝ) (same : interp p q r=(u*d.1,u*d.2)) :
      r*(screenDet d p-screenDet d q)=screenDet d p := by
    have h := congrArg (screenDet d) same
    dsimp [interp,screenDet] at *; linarith only [h]
  exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr (sides.2.trans_le sides.1)).ne' ((eq _ _ e).trans (eq _ _ f).symm))

noncomputable def rayEdges (d : ℝ × ℝ) : Finset (Fin 6) :=
  Finset.univ.filter fun i => 0≤screenDet d (corners i) ∧ screenDet d (corners (i+1))<0

private theorem two_indices (d : ScreenPlane) (nonzero : d≠0) : (rayEdges d).card=2 := by
  have nz : d.1<0 ∨ 0<d.1 ∨ d.2<0 ∨ 0<d.2 := by
    by_contra! h
    apply nonzero; apply Prod.ext <;> change _=0 <;> linarith [h.1,h.2.1,h.2.2.1,h.2.2.2]
  let a := -d.1+17*d.2
  let b := 3*d.1-3*d.2
  let c := 3*d.1-7*d.2
  let l := -17*d.1+d.2
  let r := 15*d.1+d.2
  let e := -d.1-15*d.2
  have vals : (fun i => screenDet d (corners i))=![a,b,c,l,r,e] := by
    funext i; fin_cases i <;> dsimp [a,b,c,l,r,e,screenDet,corners] <;> ring
  let count (f : Fin 6 → ℝ) : ℕ := ∑ i : Fin 6, if 0≤f i ∧ f (i+1)<0 then 1 else 0
  have eq : (rayEdges d).card=count (fun i => screenDet d (corners i)) := by
    classical
    simp [rayEdges,count,Finset.sum_boole]
  rw [eq,vals]
  unfold count
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ←add_assoc]
  change (if 0≤a ∧ b<0 then 1 else 0)+(if 0≤b ∧ c<0 then 1 else 0)+(if 0≤c ∧ l<0 then 1 else 0)+(if 0≤l ∧ r<0 then 1 else 0)+(if 0≤r ∧ e<0 then 1 else 0)+(if 0≤e ∧ a<0 then 1 else 0)=2
  by_cases ha : 0≤a <;> by_cases hb : 0≤b <;> by_cases hc : 0≤c <;>
    by_cases hl : 0≤l <;> by_cases hr : 0≤r <;> by_cases he : 0≤e
  all_goals first
    | solve | norm_num [lt_iff_not_ge,ha,hb,hc,hl,hr,he]
    | exfalso; dsimp [a,b,c,l,r,e] at *; rcases nz with n|n|n|n <;> linarith

theorem standard_two_strands (d : ℝ × ℝ) (nonzero : d≠0) :
    (rayEdges d).card=2 ∧ ∀ i : Fin 6, i∈rayEdges d ↔
      ∃! t : Ico (0:ℝ) 1, ∃ z>0, centered (polygonMap standardVertices (i,t))=(z*d.1,z*d.2) := by
  refine ⟨two_indices d nonzero,fun i => ?_⟩
  simp only [rayEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←ray_test _ _ _ (clockwise i)]
  constructor
  · rintro ⟨t,ht,z,zp,meet⟩
    let s : Ico (0:ℝ) 1 := ⟨t,ht⟩
    have hit : ∃ u>0, centered (polygonMap standardVertices (i,s))=(u*d.1,u*d.2) :=
      ⟨z,zp,(screen_eq _ _).trans meet⟩
    exact ⟨s,hit,fun j hj => ray_unique i d j s hj hit⟩
  · rintro ⟨s,⟨z,zp,meet⟩,_⟩
    exact ⟨s,s.property,z,zp,(screen_eq _ _).symm.trans meet⟩

noncomputable def screenVelocity (g : Shape) (i : Fin 6) : ScreenPlane := strand g i 1-strand g i 0

theorem positive_crossings (g : Shape) {q h : ℝ} (qp : 0<q) (hh : h∈Ioo 0 ((1-g.dTime)*q))
    {i j : Fin 6} (ij : i<j) {s t : ℝ} (hs : s∈Ico (0:ℝ) 1) (ht : t∈Ico (0:ℝ) 1)
    (cross : strand g i s=strand g j t) :
    0<screenDet (screenVelocity g i) (screenVelocity g j)*(height q h i s-height q h j t) := by
  obtain ⟨hc,hd,hp⟩ := alternating_heights g qp hh
  rcases (crossings_iff g ij hs ht).mp cross with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · apply mul_pos _ (sub_pos.mpr hc)
    have e : screenDet (screenVelocity g 0) (screenVelocity g 3)=(g.a+g.u)*(1+g.b) := by
      simp [screenVelocity,strand,screenDet] <;> ring_nf <;> tauto
    rw [e]; exact mul_pos (add_pos g.ha g.hu) (by linarith [g.hb])
  · apply mul_pos_of_neg_of_neg _ (sub_neg.mpr hd)
    have e : screenDet (screenVelocity g 2) (screenVelocity g 5)= -((g.v+g.b)*(1+g.a)) := by
      simp [screenVelocity,strand,screenDet] <;> ring_nf <;> tauto
    rw [e]; exact neg_lt_zero.mpr (mul_pos (add_pos g.hv g.hb) (by linarith [g.ha]))
  · apply mul_pos _ (sub_pos.mpr hp)
    have e : screenDet (screenVelocity g 3) (screenVelocity g 5)=(1+g.b)*(1+g.a) := by
      simp [screenVelocity,strand,screenDet] <;> ring_nf <;> tauto
    rw [e]; exact mul_pos (by linarith [g.hb]) (by linarith [g.ha])

end
end Trefoil.OneHole.Extraction.SideDiagram
