import TrexagonCompat
import ClosedArcClearance
import GoodPlaneExtraction

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

theorem simple_of_good_hits {K : AnalyticKnot} (G : GoodCut K) {a b : ℝ}
    (ab : a<b) (short : b<a+1) (ha : G.normal (K.curve a)=G.level)
    (hb : G.normal (K.curve b)=G.level) : simpleClosure K a b := by
  have ne := curve_distinct_short K ab short
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,hk,rfl⟩ ⟨t,ht,eq⟩
  have repr : K.curve t-K.curve a=(1-k) • (K.curve b-K.curve a) := by rw [eq]; unfold edge; module
  have repr' : K.curve t-K.curve b=(-k) • (K.curve b-K.curve a) := by rw [eq]; unfold edge; module
  have ta := sub_ne_zero.mp (repr ▸ smul_ne_zero (sub_ne_zero.mpr hk.2.ne') (sub_ne_zero.mpr ne))
  have tb := sub_ne_zero.mp (repr' ▸ smul_ne_zero (neg_ne_zero.mpr hk.1.ne') (sub_ne_zero.mpr ne))
  have on : G.normal (K.curve t)=G.level := by simp [eq,edge,hb,ha]; ring
  have ind := G.noThree a b t ha hb on ne ta tb
  have h := Fintype.linearIndependent_iff.mp ind ![-(1-k),1]
     (by simp [Fin.sum_univ_two,repr]; module) 1
  norm_num at h

abbrev Marks := (ℝ × ℝ) × (ℝ × ℝ)

theorem crossed_good_hits_near_of_transverse {K : AnalyticKnot} {a l r b : ℝ} {v w t : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v = edge (K.curve a) (K.curve b) w)
    (ind : LinearIndependent ℝ ![deriv K.curve t,K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), ∀ G : GoodCut K,
      G.normal (K.curve p.1.1)=G.level → G.normal (K.curve p.1.2)=G.level →
      G.normal (K.curve p.2.1)=G.level → G.normal (K.curve p.2.2)=G.level →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
        edge (K.curve p.1.2) (K.curve p.2.1) v = edge (K.curve p.1.1) (K.curve p.2.2) w := by
  let p₀ : Marks := ((a,l),(r,b))
  let V := deriv K.curve t
  let X (p : Marks) := K.curve p.2.1-K.curve p.1.2
  let Y (p : Marks) := K.curve p.2.2-K.curve p.1.1
  let Z (p : Marks) := K.curve p.1.2-K.curve p.1.1
  have c := (K.analytic.contDiff (n:=1)).continuous
  have cX : Continuous X := (c.comp continuous_snd.fst).sub (c.comp continuous_fst.snd)
  have cY : Continuous Y := (c.comp continuous_snd.snd).sub (c.comp continuous_fst.fst)
  have cZ : Continuous Z := (c.comp continuous_fst.snd).sub (c.comp continuous_fst.fst)
  let axes (p) : Fin 3 → Space := ![V,X p,Y p]
  have caxes : Continuous axes := continuous_pi (fun i => by fin_cases i <;> first | exact continuous_const | exact cX | exact cY)
  have ind₀ : LinearIndependent ℝ (axes p₀) := ind
  let rank := (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let M := basisOfLinearIndependentOfCardEqFinrank ind₀ rank
  have bv : (M : Fin 3 → Space)=axes p₀ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (M.coord i)
  have coeff (i j : Fin 3) : N i (axes p₀ j)=if j=i then 1 else 0 := by
    rw [←bv]; simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have vX : N 1 (X p₀)=1 := (coeff 1 1).trans (by simp)
  have vY : N 1 (Y p₀)=0 := (coeff 1 2).trans (if_neg (by decide))
  have wX : N 2 (X p₀)=0 := (coeff 2 1).trans (if_neg (by decide))
  have wY : N 2 (Y p₀)=1 := (coeff 2 2).trans (by simp)
  have origin : Z p₀=w • Y p₀-v • X p₀ := by
    change K.curve l-K.curve a=w • (K.curve b-K.curve a)-v • (K.curve r-K.curve l)
    have eq : edge (K.curve l) (K.curve r) v-edge (K.curve a) (K.curve b) w=0 := sub_eq_zero.mpr hit
    calc
      _ = (edge (K.curve l) (K.curve r) v-edge (K.curve a) (K.curve b) w)+(w • (K.curve b-K.curve a)-v • (K.curve r-K.curve l)) := by unfold edge; module
      _ = _ := by rw [eq,zero_add]
  let det (p) := N 1 (X p)*N 2 (Y p)-N 2 (X p)*N 1 (Y p)
  let i (p) := (N 2 (Z p)*N 1 (Y p)-N 1 (Z p)*N 2 (Y p))/det p
  let j (p) := (N 1 (X p)*N 2 (Z p)-N 2 (X p)*N 1 (Z p))/det p
  have cd : Continuous det := by dsimp [det]; fun_prop
  have d₀ : det p₀=1 := by simp [det,vX,vY,wX,wY]
  have ni := cd.continuousAt.eventually_ne (d₀.trans_ne one_ne_zero)
  have ci : ContinuousAt i p₀ := by dsimp [i]; fun_prop (disch := exact d₀.trans_ne one_ne_zero)
  have cj : ContinuousAt j p₀ := by dsimp [j]; fun_prop (disch := exact d₀.trans_ne one_ne_zero)
  have iv : i p₀=v := by simp [i,origin,d₀,vX,vY,wX,wY]
  have jw : j p₀=w := by simp [j,origin,d₀,vX,vY,wX,wY]
  filter_upwards [ni,ci (isOpen_Ioo.mem_nhds (iv ▸ hv)),cj (isOpen_Ioo.mem_nhds (jw ▸ hw)),
    (caxes.continuousAt (x:=p₀)) ind₀.eventually] with p nz hi hj independent
  intro G ha hl hr hb
  have Hx : G.normal (X p)=0 := by simp [X,hr,hl]
  have Hy : G.normal (Y p)=0 := by simp [Y,hb,ha]
  have HV : G.normal V≠0 := by
    intro bad
    let B := basisOfLinearIndependentOfCardEqFinrank independent rank
    have bc : (B : Fin 3 → Space)=axes p := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have vanish (k) : G.normal (B k)=0 := by rw [congrFun bc k]; fin_cases k <;> assumption
    have value := congrArg G.normal (B.sum_repr (deriv K.curve p.2.2))
    simp only [map_sum,map_smul,vanish,smul_zero,Finset.sum_const_zero] at value
    exact G.transverse _ hb value.symm
  let E := Z p+i p • X p-j p • Y p
  have zero1 : N 1 E=0 := by
    simp only [E,map_sub,map_add,map_smul,smul_eq_mul,i,j]
    field_simp [nz]; dsimp [det]; ring
  have zero2 : N 2 E=0 := by
    simp only [E,map_sub,map_add,map_smul,smul_eq_mul,i,j]
    field_simp [nz]; dsimp [det]; ring
  have decomp := M.sum_repr E
  rw [Fin.sum_univ_three] at decomp
  change N 0 E • M 0+N 1 E • M 1+N 2 E • M 2=E at decomp
  rw [zero1,zero2,zero_smul,zero_smul,add_zero,add_zero,congrFun bv 0] at decomp
  have flat : G.normal E=0 := by simp [E,Z,Hx,Hy,hl,ha]
  change N 0 E • V=E at decomp
  rw [←decomp,map_smul,smul_eq_mul] at flat
  have z := (mul_eq_zero.mp flat).resolve_right HV
  rw [z,zero_smul] at decomp
  refine ⟨i p,hi,j p,hj,sub_eq_zero.mp ?_⟩
  calc
    _ = E := by dsimp [E,X,Y,Z,edge]; module
    _ = 0 := decomp.symm

theorem crossed_good_hits_near {K : AnalyticKnot} {a l r b : ℝ} (pair : NonsplitQuad K a l r b) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), ∀ G : GoodCut K,
      G.normal (K.curve p.1.1)=G.level → G.normal (K.curve p.1.2)=G.level →
      G.normal (K.curve p.2.1)=G.level → G.normal (K.curve p.2.2)=G.level →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
        edge (K.curve p.1.2) (K.curve p.2.1) v = edge (K.curve p.1.1) (K.curve p.2.2) w := by
  obtain ⟨_,_,_,_,⟨v,hv,w,hw,hit⟩,⟨t,_,ind⟩,_⟩ := pair
  exact crossed_good_hits_near_of_transverse hv hw hit ind

theorem nonsplitQuad_of_nearby_good_hits {K : AnalyticKnot} {a l r b : ℝ}
    (pair : NonsplitQuad K a l r b) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), ∀ G : GoodCut K,
      G.normal (K.curve p.1.1)=G.level → G.normal (K.curve p.1.2)=G.level →
      G.normal (K.curve p.2.1)=G.level → G.normal (K.curve p.2.2)=G.level →
      ¬SphereSeparated (closedArc K p.1.1 p.1.2) (closedArc K p.2.1 p.2.2) →
      NonsplitQuad K p.1.1 p.1.2 p.2.1 p.2.2 := by
  have crosses := crossed_good_hits_near pair
  obtain ⟨al,lr,rb,short,_,⟨t,member,tr⟩,_,_,apart,_⟩ := pair
  let p₀ : Marks := ((a,l),(r,b))
  let marks (p : Marks) : Fin 4 → ℝ := ![p.1.1,p.1.2,p.2.1,p.2.2]
  have cm (j) : Continuous (fun p => marks p j) := by
    fin_cases j <;> first | exact continuous_fst.fst | exact continuous_fst.snd | exact continuous_snd.fst | exact continuous_snd.snd
  have which : ∃ j, marks p₀ j=t := by
    simp only [mem_insert_iff,mem_singleton_iff] at member
    rcases member with h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  obtain ⟨j,hj⟩ := which
  let axes (p : Marks) : Fin 3 → Space :=
    ![deriv K.curve (marks p j),K.curve p.2.1-K.curve p.1.2,K.curve p.2.2-K.curve p.1.1]
  have c := (K.analytic.contDiff (n:=1)).continuous
  have derivC : Continuous (deriv K.curve) := (K.analytic.contDiff (n:=1)).continuous_deriv (by norm_num)
  have axc : Continuous axes := continuous_pi (fun i => by
    fin_cases i
    · exact derivC.comp (cm j)
    · exact (c.comp continuous_snd.fst).sub (c.comp continuous_fst.snd)
    · exact (c.comp continuous_snd.snd).sub (c.comp continuous_fst.fst))
  have init : LinearIndependent ℝ (axes p₀) := by simpa only [axes,hj,p₀] using! tr
  have o₁ : ∀ᶠ p : Marks in 𝓝 p₀, p.1.1<p.1.2 := (isOpen_lt continuous_fst.fst continuous_fst.snd).mem_nhds al
  have o₂ : ∀ᶠ p : Marks in 𝓝 p₀, p.1.2<p.2.1 := (isOpen_lt continuous_fst.snd continuous_snd.fst).mem_nhds lr
  have o₃ : ∀ᶠ p : Marks in 𝓝 p₀, p.2.1<p.2.2 := (isOpen_lt continuous_snd.fst continuous_snd.snd).mem_nhds rb
  have o₄ : ∀ᶠ p : Marks in 𝓝 p₀, p.2.2<p.1.1+1 := (isOpen_lt continuous_snd.snd (continuous_fst.fst.add continuous_const)).mem_nhds short
  filter_upwards [crosses,closedArc_disjoint_near al rb apart,(axc.continuousAt (x:=p₀)) init.eventually,o₁,o₂,o₃,o₄]
    with p crosses clear independent al' lr' rb' short'
  intro G ga gl gr gb ns
  change p.1.1<p.1.2 at al'
  change p.1.2<p.2.1 at lr'
  change p.2.1<p.2.2 at rb'
  change p.2.2<p.1.1+1 at short'
  refine ⟨al',lr',rb',short',crosses G ga gl gr gb,⟨marks p j,?_,independent⟩,
    simple_of_good_hits G al' (by linarith) ga gl,simple_of_good_hits G rb' (by linarith) gr gb,clear,ns⟩
  fin_cases j <;> simp [marks]

end
end Trefoil.OneHole.Extraction
