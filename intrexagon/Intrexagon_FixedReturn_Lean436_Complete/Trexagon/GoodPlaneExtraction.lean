import TrexagonCompat
import ExtractFromLoops
import SourceCrossingResolution

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

structure GoodCut (K : AnalyticKnot) where
  normal : Space →L[ℝ] ℝ
  level : ℝ
  transverse : ∀ t, normal (K.curve t) = level → normal (deriv K.curve t) ≠ 0
  noThree : ∀ a b c, normal (K.curve a) = level → normal (K.curve b) = level →
    normal (K.curve c) = level → K.curve b ≠ K.curve a → K.curve c ≠ K.curve a →
    K.curve c ≠ K.curve b → LinearIndependent ℝ ![K.curve b-K.curve a,K.curve c-K.curve a]

private theorem independent_three {N : Space →L[ℝ] ℝ} {x y z : Space}
    (nx : N x ≠ 0) (ny : N y=0) (nz : N z=0)
    (ind : LinearIndependent ℝ ![y,z]) : LinearIndependent ℝ ![x,y,z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  simp only [Fin.sum_univ_three] at eq
  change k 0 • x+k 1 • y+k 2 • z=0 at eq
  have tests := congrArg N eq
  simp only [map_add,map_smul,ny,nz,smul_zero,add_zero,map_zero,smul_eq_mul,mul_zero] at tests
  have kz := (mul_eq_zero.mp tests).resolve_right nx
  rw [kz,zero_smul,zero_add] at eq
  have tail := Fintype.linearIndependent_iff.mp ind ![k 1,k 2]
  have both := tail (by simpa [Fin.sum_univ_two] using! eq)
  fin_cases i
  · exact kz
  · exact both 0
  · exact both 1

private theorem ind_last {N : Space →L[ℝ] ℝ} {x y z : Space}
    (ind : LinearIndependent ℝ ![x,y]) (nx : N x=0) (ny : N y=0) (nz : N z≠0) :
    LinearIndependent ℝ ![x,y,z] := by
  have H := independent_three nz nx ny ind
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have h := Fintype.linearIndependent_iff.mp H ![k 2,k 0,k 1]
  have all := h (by simpa [Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using! eq)
  fin_cases i
  · exact all 1
  · exact all 2
  · exact all 0

private theorem shift_pair {A B R : Space} {w : ℝ} (hw : w<1)
    (base : LinearIndependent ℝ ![A-B,R-B]) :
    LinearIndependent ℝ ![B-edge A B w,R-edge A B w] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  simp only [Fin.sum_univ_two] at eq
  change k 0 • (B-edge A B w)+k 1 • (R-edge A B w)=0 at eq
  have sum : ((w-1)*(k 0+k 1)) • (A-B)+k 1 • (R-B)=0 := by
    calc
      _ = k 0 • (B-edge A B w)+k 1 • (R-edge A B w) := by unfold edge; module
      _ = 0 := eq
  have all := Fintype.linearIndependent_iff.mp base ![(w-1)*(k 0+k 1),k 1]
    (by simpa [Fin.sum_univ_two] using! sum)
  have k1 : k 1=0 := all 1
  have k0 : (w-1)*(k 0+k 1)=0 := all 0
  rw [k1,add_zero] at k0
  fin_cases i
  · exact (mul_eq_zero.mp k0).resolve_left (sub_ne_zero.mpr hw.ne)
  · exact k1

private theorem height_edge (N : Space →L[ℝ] ℝ) (X Y : Space) (t : ℝ) :
    N (edge X Y t)=(1-t)*N X+t*N Y := by simp [edge]

theorem curve_distinct_short (K : AnalyticKnot) {x y : ℝ} (lt : x<y) (short : y<x+1) :
    K.curve y ≠ K.curve x := by
  let n := ⌊x⌋
  have h₁ : x-(n:ℝ)∈Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by
    exact Int.fract_lt_one x⟩
  have H := Cap.distinct_anchor K h₁ (u := y-(n:ℝ))
    (show y-(n:ℝ)∈Ioo (x-(n:ℝ)) (x-(n:ℝ)+1) by constructor <;> linarith)
  have per (t : ℝ) : K.curve (t-(n:ℝ))=K.curve t := by
    simpa using! K.periodic.sub_int_mul_eq (x:=t) n
  rwa [per,per] at H

theorem exclude_coplanar_contact_of_geometry {K : AnalyticKnot} {a l r b s f z : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hs : s∈Ioo a l) (hf : f∈Icc r b)
    (hz : z∈Ioo (0:ℝ) 1) (hit : K.curve f=edge (K.curve a) (K.curve s) z)
    (bad : ¬LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b]) :
    False := by
  have al := pair.al
  have lr := pair.lr
  have rb := pair.rb
  have short := pair.span
  have ab := (al.trans lr).trans rb
  have base := G.noThree b a r hb ha hr (curve_distinct_short K ab short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have onF : G.normal (K.curve f)=G.level := by
    by_contra off
    exact bad (ind_last base (by rw [map_sub,ha,hb,sub_self])
      (by rw [map_sub,hr,hb,sub_self]) (by rwa [map_sub,hb,sub_ne_zero]))
  have eq := congrArg G.normal hit
  rw [height_edge,ha,onF] at eq
  have zero : z*(G.normal (K.curve s)-G.level)=0 := by linear_combination -eq
  have onS := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hz.1.ne')
  have tri := G.noThree a s f ha onS onF (curve_distinct_short K hs.1 (by linarith [hs.2]))
    (curve_distinct_short K (by linarith [hf.1]) (by linarith [hf.2]))
    (curve_distinct_short K (by linarith [hs.2,hf.1]) (by linarith [hf.2,hs.1]))
  have dep : z • (K.curve s-K.curve a)+(-1:ℝ) • (K.curve f-K.curve a)=0 := by
    rw [hit]; unfold edge; module
  have impossible := Fintype.linearIndependent_iff.mp tri ![z,-1]
    (by simpa [Fin.sum_univ_two] using! dep) 1
  norm_num at impossible

theorem exclude_coplanar_contact {K : AnalyticKnot} {a l r b s f z : ℝ}
    (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hs : s∈Ioo a l) (hf : f∈Icc r b)
    (hz : z∈Ioo (0:ℝ) 1) (hit : K.curve f=edge (K.curve a) (K.curve s) z)
    (bad : ¬LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b]) :
    False :=
  exclude_coplanar_contact_of_geometry (cutGeometry_of_nonsplit pair) G ha hr hb hs hf hz hit bad

theorem six_of_good_cut_hits {K : AnalyticKnot} {a l r b : ℝ} (np : ¬ LiesInPlane K)
    (pair : CutGeometry K a l r b) (hits : CutHits K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ P : Space, (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      (SideSix K a l r b P ∨ CurvedSix K a l r b) := by
  obtain ⟨P,marks,out⟩ := extraction_at_cut_hits np pair hits
  refine ⟨P,marks,?_⟩
  obtain ⟨v,hv,w,hw,_,Pdef⟩ := marks
  have al := pair.al
  have lr := pair.lr
  have rb := pair.rb
  have short := pair.span
  have ab := (al.trans lr).trans rb
  have base := G.noThree b a r hb ha hr (curve_distinct_short K ab short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have base₂ := shift_pair hw.2 base
  rw [←Pdef] at base₂
  have hP : G.normal P=G.level := by
    rw [Pdef,height_edge,ha,hb]; ring
  rcases out with side|curved|⟨s,hs,t,ht,c,hc,hit,bad⟩|⟨s,hs,f,hf,z,hz,hit,bad⟩
  · exact .inl side
  · exact .inr curved
  · exfalso
    have eq := congrArg G.normal hit
    rw [height_edge,height_edge,ha,hb,hr] at eq
    have zero : t*(G.normal (K.curve s)-G.level)=0 := by linear_combination eq
    have on := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left ht.1.ne')
    exact bad (independent_three (G.transverse s on) (by rw [map_sub,hb,hP,sub_self])
      (by rw [map_sub,hr,hP,sub_self]) base₂)
  · exact (exclude_coplanar_contact_of_geometry pair G ha hr hb hs hf hz hit bad).elim

theorem six_of_good_cut {K : AnalyticKnot} {a l r b : ℝ} (np : ¬ LiesInPlane K)
    (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ P : Space, (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      (SideSix K a l r b P ∨ CurvedSix K a l r b) :=
  six_of_good_cut_hits np (cutGeometry_of_nonsplit pair) (extraction_dichotomy pair) G ha hr hb

noncomputable def seg (X Y : Space) : Set Space := range (fun t : Time => edge X Y t)
noncomputable def triangleRim (A B C : Space) : Set Space := seg A B ∪ seg A C ∪ seg B C
noncomputable def triangleDisk (B R F : Space) : Set Space :=
  range (fun jk : Time × Time => edge (edge B R jk.1) F jk.2)

private theorem rim_sub_disk (B R F : Space) : triangleRim B R F ⊆ triangleDisk B R F := by
  rintro _ ((⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩)
  · exact ⟨(t,0),by simp [edge]⟩
  · exact ⟨(0,t),by simp [edge]⟩
  · exact ⟨(1,t),by simp [edge]⟩

private theorem weights_unique {A B R F : Space}
    (base : LinearIndependent ℝ ![A-B,R-B,F-B]) {i j x y : ℝ}
    (eq : i • (R-B)+j • (F-B)=x • (R-B)+y • (F-B)) : i=x ∧ j=y := by
  have zero : (i-x) • (R-B)+(j-y) • (F-B)=0 := by
    calc
      _ = (i • (R-B)+j • (F-B))-(x • (R-B)+y • (F-B)) := by module
      _ = 0 := sub_eq_zero.mpr eq
  have all := Fintype.linearIndependent_iff.mp base ![0,i-x,j-y]
    (by simpa [Fin.sum_univ_three] using! zero)
  exact ⟨sub_eq_zero.mp (all 1), sub_eq_zero.mp (all 2)⟩

private theorem weights_off_rim {A B R F : Space} {ε : ℝ}
    (base : LinearIndependent ℝ ![A-B,R-B,F-B]) (he : ε∈Ioo (0:ℝ) 1) :
    (ε/2) • B+(ε/2) • R+(1-ε) • F ∉ triangleRim B R F := by
  let T := (ε/2) • B+(ε/2) • R+(1-ε) • F
  have diff : T-B=(ε/2) • (R-B)+(1-ε) • (F-B) := by dsimp [T]; module
  have impossible {p q : ℝ} (eq : T-B=p • (R-B)+q • (F-B)) :
      ε/2=p ∧ 1-ε=q := weights_unique base (diff.symm.trans eq)
  rintro ((⟨t,hit⟩|⟨t,hit⟩)|⟨t,hit⟩)
  · have eq : T-B=(t:ℝ) • (R-B)+(0:ℝ) • (F-B) := by change _-_=_; rw [show T=edge B R t from hit.symm]; unfold edge; module
    linarith [(impossible eq).2,he.2]
  · have eq : T-B=(0:ℝ) • (R-B)+(t:ℝ) • (F-B) := by rw [show T=edge B F t from hit.symm]; unfold edge; module
    linarith [(impossible eq).1,he.1]
  · have eq : T-B=(1-(t:ℝ)) • (R-B)+(t:ℝ) • (F-B) := by rw [show T=edge R F t from hit.symm]; unfold edge; module
    obtain ⟨l,r⟩ := impossible eq
    linarith [he.1]

noncomputable def CurvedDiskPiercing (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1,
      let A := K.curve a
      let E := K.curve s
      let L := K.curve l
      let B := K.curve b
      let R := K.curve r
      let F := K.curve f
      let X := edge A E z
      triangleRim A E L ∩ triangleDisk B R F = {X} ∧
      Disjoint (triangleRim A E L) (triangleRim B R F) ∧
      (∃ ε∈Ioo (0:ℝ) 1, X=(ε/2) • B+(ε/2) • R+(1-ε) • F ∧
        LinearIndependent ℝ ![A-B,R-B,F-B]) ∧
      ∃ N : Space →L[ℝ] ℝ, N (A-B)>0 ∧ N (E-B)<0 ∧
        ∀ y∈triangleDisk B R F, N (y-B)=0

theorem curved_rims_single_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (six : CurvedSix K a l r b) :
    CurvedDiskPiercing K a l r b := by
  obtain ⟨s,hs,f,hf,z,hz,ε,he,hit,ind,clearA,clearE,N,nA,nR,nF,unique⟩ := six
  refine ⟨s,hs,f,hf,z,hz,?_⟩
  dsimp only
  let A := K.curve a
  let E := K.curve s
  let L := K.curve l
  let B := K.curve b
  let R := K.curve r
  let F := K.curve f
  let X := edge A E z
  have diskZero : ∀ y∈triangleDisk B R F, N (y-B)=0 := by
    rintro _ ⟨⟨j,k⟩,rfl⟩
    have e : edge (edge B R j) F k-B=
        ((1-(k:ℝ))*(j:ℝ)) • (R-B)+(k:ℝ) • (F-B) := by unfold edge; module
    rw [e,map_add,map_smul,map_smul,nR,nF,smul_zero,smul_zero,add_zero]
  have Xin : X∈triangleDisk B R F := by
    refine ⟨(⟨1/2,by constructor <;> norm_num⟩,⟨1-ε,⟨by linarith [he.2],by linarith [he.1]⟩⟩),?_⟩
    change edge (edge B R (1/2)) F (1-ε)=edge A E z
    rw [show edge A E z=_ from hit]
    unfold edge B R F; module
  have intersection : triangleRim A E L ∩ triangleDisk B R F = {X} := by
    ext y
    constructor
    · rintro ⟨((⟨i,eq⟩|⟨i,eq⟩)|⟨i,eq⟩),inside⟩
      · have h := diskZero y inside
        rw [←eq] at h
        have t := (unique i).mp h
        exact eq ▸ (by change edge A E i=X; rw [t])
      · obtain ⟨⟨j,k⟩,h⟩ := inside
        exact (clearA i j k (eq.trans h.symm)).elim
      · obtain ⟨⟨j,k⟩,h⟩ := inside
        exact (clearE i j k (eq.trans h.symm)).elim
    · rintro rfl
      exact ⟨Or.inl (Or.inl ⟨⟨z,hz.1.le,hz.2.le⟩,rfl⟩),Xin⟩
  have outside : X∉triangleRim B R F := by
    change edge A E z ∉ _
    rw [show edge A E z=_ from hit]
    exact weights_off_rim ind he
  refine ⟨intersection,Set.disjoint_left.mpr (fun {y} hy hrim => ?_),⟨ε,he,hit,ind⟩,N,by rw [nA]; norm_num,?_,diskZero⟩
  · have atX : _ ∈ ({X} : Set Space) := intersection ▸ (show _∈triangleRim A E L ∩ triangleDisk B R F from
        ⟨hy,rim_sub_disk B R F hrim⟩)
    exact outside (Set.mem_singleton_iff.mp atX ▸ hrim)
  · have h := diskZero X Xin
    have e : X-B=(1-z) • (A-B)+z • (E-B) := by dsimp [X,edge]; module
    rw [e,map_add,map_smul,map_smul,nA] at h
    change (1-z)*1+z*N (E-B)=0 at h
    change N (E-B)<0
    exact lt_of_not_ge (fun hge => (by nlinarith [mul_nonneg hz.1.le hge,hz.2] : False))

private theorem edge_sub (x y o : Space) (t : ℝ) :
    edge x y t-o=(1-t) • (x-o)+t • (y-o) := by unfold edge; module

noncomputable def SideDiskPiercing (K : AnalyticKnot) (a l r b : ℝ) (P : Space) : Prop :=
    ∃ x y, a<x ∧ x<y ∧ y<l ∧
      ∃ k∈Ioo (0:ℝ) 1,
        let A := K.curve a
        let X := K.curve x
        let Y := K.curve y
        let L := K.curve l
        let B := K.curve b
        let R := K.curve r
        let path := seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L
        path ∩ triangleDisk P B R = {edge X Y k} ∧
        Disjoint path (triangleRim P B R) ∧
        (edge X Y k ∉ seg L R ∧ edge X Y k ∉ seg R B ∧ edge X Y k ∉ seg B A) ∧
        ∃ N : Space →L[ℝ] ℝ, N (X-P)*N (Y-P)<0 ∧
          N (A-P)=0 ∧ N (L-P)=0 ∧ N (R-P)=0 ∧ N (B-P)=0 ∧
          (∀ t, N (edge X Y t-P)=0 ↔ t=k) ∧ ∀ z∈triangleDisk P B R, N (z-P)=0

theorem side_rims_single_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space}
    {v w : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (left : P=edge (K.curve l) (K.curve r) v) (right : P=edge (K.curve a) (K.curve b) w)
    {n : Space} (basisInd : LinearIndependent ℝ ![n,K.curve b-P,K.curve r-P])
    (six : SideSix K a l r b P) :
    SideDiskPiercing K a l r b P := by
  obtain ⟨x,y,ax,xy,yl,k,hk,α,β,γ,hα,hβ,hγ,total,hit,N,_,nB,nR,unique⟩ := six
  refine ⟨x,y,ax,xy,yl,k,hk,?_⟩
  dsimp only
  let A := K.curve a
  let L := K.curve l
  let B := K.curve b
  let R := K.curve r
  let X := K.curve x
  let Y := K.curve y
  let T := edge X Y k
  let path := seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L
  let M := basisOfLinearIndependentOfCardEqFinrank basisInd
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv := coe_basisOfLinearIndependentOfCardEqFinrank basisInd
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  let coord (i : Fin 3) := LinearMap.toContinuousLinearMap (M.coord i)
  have value (i j : Fin 3) : coord i (![n,B-P,R-P] j) = if j=i then 1 else 0 := by
    rw [←bv]; change coord i (M j)=_; simp [coord,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  let H := coord 1 + coord 2
  have bH : H (B-P)=1 := by
    change coord 1 (![n,B-P,R-P] 1)+coord 2 (![n,B-P,R-P] 1)=1
    rw [value,value]; norm_num <;> decide
  have rH : H (R-P)=1 := by
    change coord 1 (![n,B-P,R-P] 2)+coord 2 (![n,B-P,R-P] 2)=1
    rw [value,value]; norm_num <;> decide
  have aff (D : Space →L[ℝ] ℝ) (U V : Space) (s : ℝ) :
      D (edge U V s-P)=(1-s)*D (U-P)+s*D (V-P) := by rw [edge_sub]; simp
  have baseNeg {U V : Space} {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (cross : P=edge U V s)
      (eq : H (V-P)=1) : H (U-P)<0 := by
    have rel := aff H U V s
    rw [←cross,sub_self,map_zero,eq,mul_one] at rel
    exact lt_of_not_ge (fun z => (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) z,hs.1] : False))
  have aH := baseNeg hw right bH
  have lH := baseNeg hv left rH
  have baseZero {U V : Space} {s : ℝ} (hs : s<1) (cross : P=edge U V s)
      (eq : N (V-P)=0) : N (U-P)=0 := by
    have rel := aff N U V s
    rw [←cross,sub_self,map_zero,eq,mul_zero,add_zero] at rel
    exact (mul_eq_zero.mp rel.symm).resolve_left (sub_pos.mpr hs).ne'
  have aN := baseZero hw.2 right nB
  have lN := baseZero hv.2 left nR
  have disk (z) (inD : z∈triangleDisk P B R) : N (z-P)=0 ∧ 0≤H (z-P) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := inD
    change N (edge (edge P B i) R j-P)=0 ∧ 0≤H (edge (edge P B i) R j-P)
    rw [aff,aff,aff,aff,sub_self,map_zero,map_zero,nB,nR,bH,rH]
    simp only [mul_zero,add_zero,zero_add,mul_one,true_and]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr j.property.2) i.property.1) j.property.1
  have xN : N (X-P)≠0 := by
    intro z
    exact hk.1.ne ((unique 0).mp (by simpa [edge,X] using! z))
  have yN : N (Y-P)≠0 := by
    intro z
    exact hk.2.ne' ((unique 1).mp (by simpa [edge,Y] using! z))
  have opposite : N (X-P)*N (Y-P)<0 := by
    have atK := (unique k).mpr rfl
    rw [aff] at atK
    by_cases px : 0<N (X-P)
    · apply mul_neg_of_pos_of_neg px
      exact lt_of_not_ge (fun h => (by nlinarith [mul_pos (sub_pos.mpr hk.2) px,mul_nonneg hk.1.le h] : False))
    · apply mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt px) xN)
      have nx := lt_of_le_of_ne (le_of_not_gt px) xN
      have neg := mul_neg_of_pos_of_neg (sub_pos.mpr hk.2) nx
      apply lt_of_not_ge
      intro h
      linarith [mul_nonpos_of_nonneg_of_nonpos hk.1.le h]
  have Tdiff : T-P=β • (B-P)+γ • (R-P) := by
    change edge (K.curve x) (K.curve y) k-P=_
    rw [hit,show α=1-β-γ by linarith]; dsimp [B,R]; module
  have Tdisk : T∈triangleDisk P B R := by
    have pos : 0<1-γ := by linarith
    let u := β/(1-γ)
    have eu : (1-γ)*u=β := by dsimp [u]; field_simp
    refine ⟨(⟨u,⟨(div_pos hβ pos).le,(div_le_one pos).mpr (by linarith)⟩⟩,
        ⟨γ,⟨hγ.le,by linarith⟩⟩),?_⟩
    change edge (edge P B u) R γ=T
    have diff : edge (edge P B u) R γ-P=T-P := by
      rw [edge_sub,edge_sub,Tdiff,sub_self,smul_zero,zero_add,smul_smul,eu]
    simpa using! congrArg (fun z : Space => z+P) diff
  have Toff : T∉triangleRim P B R := by
    have both {i j : ℝ} (eq : T-P=i • (B-P)+j • (R-P)) : β=i ∧ γ=j := by
      have z : (β-i) • (B-P)+(γ-j) • (R-P)=0 := by
        calc
          _ = (β • (B-P)+γ • (R-P))-(i • (B-P)+j • (R-P)) := by module
          _ = 0 := sub_eq_zero.mpr (Tdiff.symm.trans eq)
      have coeff := Fintype.linearIndependent_iff.mp basisInd ![0,β-i,γ-j] (by simpa [Fin.sum_univ_three] using! z)
      exact ⟨sub_eq_zero.mp (coeff 1),sub_eq_zero.mp (coeff 2)⟩
    rintro ((⟨i,ei⟩|⟨i,ei⟩)|⟨i,ei⟩)
    · have bad := both (i:=(i:ℝ)) (j:=0) (by rw [←ei]; unfold edge; module)
      linarith [bad.2]
    · have bad := both (i:=0) (j:=(i:ℝ)) (by rw [←ei]; unfold edge; module)
      linarith [bad.1]
    · have bad := both (i:=1-(i:ℝ)) (j:=(i:ℝ)) (by rw [←ei]; unfold edge; module)
      linarith [bad.1,bad.2]
  have single : path ∩ triangleDisk P B R={T} := by
    ext z; constructor
    · rintro ⟨mem,inD⟩
      obtain ⟨zero,nonneg⟩ := disk _ inD
      rcases mem with (((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)
      · rw [aff,aN,mul_zero,zero_add] at zero
        have e := (mul_eq_zero.mp zero).resolve_right xN
        rw [aff,e] at nonneg; simp only [sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at nonneg
        exact ((not_le_of_gt aH) nonneg).elim
      · have e := (unique i).mp zero
        exact show edge X Y i=T by rw [e]
      · rw [aff,lN,mul_zero,add_zero] at zero
        have e : (i:ℝ)=1 := by linarith [(mul_eq_zero.mp zero).resolve_right yN]
        rw [aff,e] at nonneg; simp only [sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at nonneg
        exact ((not_le_of_gt lH) nonneg).elim
      · rw [aff] at nonneg
        exact (not_lt_of_ge nonneg ((convex_Iio (0:ℝ)) aH lH
          (sub_nonneg.mpr i.property.2) i.property.1 (by ring))).elim
    · rintro rfl
      exact ⟨Or.inl (Or.inl (Or.inr ⟨⟨k,hk.1.le,hk.2.le⟩,rfl⟩)),Tdisk⟩
  have b1 : coord 1 (B-P)=1 := by simpa using! value 1 1
  have r1 : coord 1 (R-P)=0 := by simpa [show (2:Fin 3)≠1 by decide] using! value 1 2
  have b2 : coord 2 (B-P)=0 := by simpa [show (1:Fin 3)≠2 by decide] using! value 2 1
  have r2 : coord 2 (R-P)=1 := by simpa using! value 2 2
  have l1 : coord 1 (L-P)=0 := by
    have e := aff (coord 1) L R v
    rw [←left,sub_self,map_zero,r1,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr hv.2).ne'
  have a2 : coord 2 (A-P)=0 := by
    have e := aff (coord 2) A B w
    rw [←right,sub_self,map_zero,b2,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr hw.2).ne'
  have miss1 : T∉seg L R := by
    rintro ⟨u,eq⟩
    have eq' := aff (coord 1) L R u
    change edge L R u=T at eq
    rw [eq,Tdiff,map_add,map_smul,map_smul,b1,r1,l1] at eq'
    simp at eq'; linarith
  have miss2 : T∉seg R B := by
    rintro ⟨u,eq⟩
    have eq' := aff H R B u
    change edge R B u=T at eq
    rw [eq,Tdiff,map_add,map_smul,map_smul,bH,rH] at eq'
    simp at eq'; linarith
  have miss3 : T∉seg B A := by
    rintro ⟨u,eq⟩
    have eq' := aff (coord 2) B A u
    change edge B A u=T at eq
    rw [eq,Tdiff,map_add,map_smul,map_smul,b2,r2,a2] at eq'
    simp at eq'; linarith
  refine ⟨single,Set.disjoint_left.mpr (fun {z} hz hrim => ?_),⟨miss1,miss2,miss3⟩,N,opposite,aN,lN,nR,nB,unique,fun z hz => (disk z hz).1⟩
  have atT : z∈({T}:Set Space) := single ▸ (show z∈path ∩ triangleDisk P B R from
    ⟨hz,rim_sub_disk P B R hrim⟩)
  exact Toff (Set.mem_singleton_iff.mp atT ▸ hrim)

theorem disk_piercing_of_cut_hits {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : CutGeometry K a l r b) (hits : CutHits K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ P : Space, (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      (SideDiskPiercing K a l r b P ∨ CurvedDiskPiercing K a l r b) := by
  obtain ⟨P,marks,six⟩ := six_of_good_cut_hits np pair hits G ha hr hb
  refine ⟨P,marks,?_⟩
  rcases six with side|curved
  · obtain ⟨v,hv,w,hw,hL,hA⟩ := marks
    have al := pair.al
    have lr := pair.lr
    have rb := pair.rb
    have short := pair.span
    have base := G.noThree b a r hb ha hr (curve_distinct_short K (by linarith) short).symm
      (curve_distinct_short K rb (by linarith)).symm (curve_distinct_short K (al.trans lr) (by linarith))
    have inP : G.normal P=G.level := by rw [hA,height_edge,ha,hb]; ring
    have dirs := shift_pair hw.2 base
    rw [←hA] at dirs
    have ind := independent_three (G.transverse a ha) (by rw [map_sub,hb,inP,sub_self])
      (by rw [map_sub,hr,inP,sub_self]) dirs
    exact Or.inl (side_rims_single_piercing hv hw hL hA ind side)
  · exact Or.inr (curved_rims_single_piercing curved)

theorem disk_piercing_of_good_cut {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ P : Space, (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      (SideDiskPiercing K a l r b P ∨ CurvedDiskPiercing K a l r b) :=
  disk_piercing_of_cut_hits np (cutGeometry_of_nonsplit pair) (extraction_dichotomy pair) G ha hr hb

theorem source_resolutions_at_cut {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
      ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
        r<b+h ∧ b+h<a+1 ∧ Disjoint (seg (K.curve a) (K.curve (b+h))) (seg (K.curve l) (K.curve r)) ∧
        ∃ s∈Ioo (0:ℝ) 1, ∃ t∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) s-edge (K.curve l) (K.curve r) t=z • deriv K.curve b := by
  obtain ⟨v,hv,w,hw,cross⟩ := pair.cross
  let P := edge (K.curve a) (K.curve b) w
  have hL : P = edge (K.curve l) (K.curve r) v := cross.symm
  have hA : P = edge (K.curve a) (K.curve b) w := rfl
  obtain ⟨_,_,rb,short,_,⟨j,_,old⟩,_⟩ := pair
  have dirs : LinearIndependent ℝ ![K.curve r-K.curve l,K.curve b-K.curve a] := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    have H := Fintype.linearIndependent_iff.mp old ![0,x 0,x 1] (by
      simpa [Fin.sum_univ_three,Fin.sum_univ_two] using! hx)
    fin_cases i
    · exact H 1
    · exact H 2
  have hP : G.normal P=G.level := by rw [hA,height_edge,ha,hb]; ring
  have hl : G.normal (K.curve l)=G.level := by
    rw [hL,height_edge,hr] at hP
    have zero : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hv.2.ne'))
  have trans := independent_three (G.transverse b hb) (by rw [map_sub,hr,hl,sub_self])
    (by rw [map_sub,hb,ha,sub_self]) dirs
  have ends : ∀ᶠ h in 𝓝 (0:ℝ), b+h∈Ioo r (a+1) :=
    (continuousAt_const.add continuousAt_id).eventually (isOpen_Ioo.mem_nhds (by
      simpa using! (show b ∈ Ioo r (a+1) from ⟨rb,short⟩)))

  filter_upwards [ends,source_crossing_resolutions K hv hw (hL.symm.trans hA) trans] with h bound res
  intro off
  obtain ⟨s,hs,t,ht,z,eq,sign,unique⟩ := res
  refine ⟨bound.1,bound.2,Set.disjoint_left.mpr ?_,s,hs,t,ht,z,sign off,eq⟩
  rintro _ ⟨u,rfl⟩ ⟨v',hit⟩
  change edge (K.curve l) (K.curve r) v'=edge (K.curve a) (K.curve (b+h)) u at hit
  have zz := (unique u v' 0 (by rw [hit,sub_self,zero_smul])).2.2
  have pos := sign off
  rw [←zz,mul_zero] at pos
  exact (lt_irrefl _ pos)

theorem piercing_and_source_resolutions {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ P : Space, (SideDiskPiercing K a l r b P ∨ CurvedDiskPiercing K a l r b) ∧
      ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
        r<b+h ∧ b+h<a+1 ∧ Disjoint (seg (K.curve a) (K.curve (b+h))) (seg (K.curve l) (K.curve r)) ∧
        ∃ s∈Ioo (0:ℝ) 1, ∃ t∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) s-edge (K.curve l) (K.curve r) t=z • deriv K.curve b := by
  obtain ⟨P,_,piercing⟩ := disk_piercing_of_good_cut np pair G ha hr hb
  exact ⟨P,piercing,source_resolutions_at_cut (cutGeometry_of_nonsplit pair) G ha hr hb⟩

end Trefoil.OneHole.Extraction
