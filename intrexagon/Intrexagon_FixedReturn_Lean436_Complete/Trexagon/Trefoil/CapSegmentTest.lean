import TrexagonCompat
import Trefoil.ActualCapClearance

namespace Trefoil.Tangle
open Set
noncomputable section

noncomputable def affineTestParameter {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ := by
  classical
  let root := fun i => -a i/b i
  let lower := insert (0:ℝ) ((Finset.univ.filter (fun i => 0<b i)).image root)
  let upper := insert (1:ℝ) ((Finset.univ.filter (fun i => b i<0)).image root)
  exact (lower.max' (Finset.insert_nonempty ..)+upper.min' (Finset.insert_nonempty ..))/2

noncomputable def satisfiesAffineRows {ι : Type*} (a b : ι → ℝ) (strict : ι → Bool) (q : ℝ) : Prop :=
  q∈Icc (0:ℝ) 1 ∧ ∀ i, 0≤a i+q*b i ∧ (strict i=true → 0<a i+q*b i)

theorem affine_rows_at_test_parameter {ι : Type*} [Fintype ι] (a b : ι → ℝ) (strict : ι → Bool) :
    (∃ q, satisfiesAffineRows a b strict q) ↔ satisfiesAffineRows a b strict (affineTestParameter a b) := by
  classical
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨w,window,rows⟩
  let root := fun i => -a i/b i
  let lower := insert (0:ℝ) ((Finset.univ.filter (fun i => 0<b i)).image root)
  let upper := insert (1:ℝ) ((Finset.univ.filter (fun i => b i<0)).image root)
  let L := lower.max' (Finset.insert_nonempty ..)
  let R := upper.min' (Finset.insert_nonempty ..)
  let q := (L+R)/2
  change satisfiesAffineRows a b strict q
  have lo : 0≤L := lower.le_max' 0 (Finset.mem_insert_self ..)
  have hi : R≤1 := upper.min'_le 1 (Finset.mem_insert_self ..)
  have lw : L≤w := by
    apply lower.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|inRows
    · exact window.1
    · obtain ⟨i,idx,rfl⟩ := Finset.mem_image.mp inRows
      exact (div_le_iff₀ (Finset.mem_filter.mp idx).2).mpr (by linarith [(rows i).1])
  have wr : w≤R := by
    apply upper.le_min'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|inRows
    · exact window.2
    · obtain ⟨i,idx,rfl⟩ := Finset.mem_image.mp inRows
      exact (le_div_iff_of_neg (Finset.mem_filter.mp idx).2).mpr (by linarith [(rows i).1])
  rcases (lw.trans wr).eq_or_lt with eq|gap
  · have qw : q=w := by dsimp only [q]; linarith
    exact qw ▸ (show satisfiesAffineRows a b strict w from ⟨window,rows⟩)
  · have lq : L<q := by dsimp only [q]; linarith
    have qr : q<R := by dsimp only [q]; linarith
    refine ⟨⟨lo.trans lq.le,qr.le.trans hi⟩,?_⟩
    intro i
    rcases lt_trichotomy (b i) 0 with neg|zero|pos
    · have rr : R≤root i := upper.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,neg⟩,rfl⟩))
      have result := (lt_div_iff_of_neg neg).mp (qr.trans_le rr)
      exact ⟨by linarith,fun _ => by linarith⟩
    · simpa only [zero,mul_zero,add_zero] using! rows i
    · have rl : root i≤L := lower.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩,rfl⟩))
      have result := (div_lt_iff₀ pos).mp (rl.trans_lt lq)
      exact ⟨by linarith,fun _ => by linarith⟩

private noncomputable def capRows (B : Module.Basis (Fin 3) ℝ Space) (X : Space) (l : ℝ) (y : Space) : Fin 6 → ℝ :=
  let v := B.equivFun (y-X)
  ![v 0,-v 0,v 1,v 2,v 1+v 2-l,1-(v 1+v 2)]

private theorem sweptCap_coordinates (B : Module.Basis (Fin 3) ℝ Space) {A P X : Space}
    (first : B 1=A-X) (second : B 2=P-X) (l : ℝ) (x : Space) :
    x∈sweptCap X A P l ↔
      ∀ j, 0≤capRows B X l x j ∧ (j=(5:Fin 6) → 0<capRows B X l x j) := by
  let v := B.equivFun (x-X)
  have member : x∈sweptCap X A P l ↔
      v 0=0 ∧ 0≤v 1 ∧ 0≤v 2 ∧ l≤v 1+v 2 ∧ v 1+v 2<1 := by
    constructor
    · rintro ⟨b,c,bp,cp,low,short,eq⟩
      have value : x-X=b • B 1+c • B 2 := by rw [first,second,eq]; abel
      have coeff (i : Fin 3) : v i=b*(if (1:Fin 3)=i then 1 else 0)+c*(if (2:Fin 3)=i then 1 else 0) := by
        simp [v,value,Module.Basis.equivFun_self,Finsupp.single_apply]
      simpa [coeff] using! (show (0:ℝ)=0 ∧ 0≤b ∧ 0≤c ∧ l≤b+c ∧ b+c<1 from ⟨rfl,bp,cp,low,short⟩)
    · rintro ⟨zero,bp,cp,low,short⟩
      refine ⟨v 1,v 2,bp,cp,low,short,?_⟩
      have h := B.sum_repr (x-X)
      change ∑ i, v i • B i=x-X at h
      rw [Fin.sum_univ_three,zero,zero_smul,zero_add,first,second] at h
      linear_combination (norm := module) -h
  rw [member]
  constructor
  · rintro ⟨zero,bp,cp,low,short⟩ j
    let row : Fin 6 → ℝ := ![v 0,-v 0,v 1,v 2,v 1+v 2-l,1-(v 1+v 2)]
    change 0≤row j ∧ (j=(5:Fin 6) → 0<row j)
    fin_cases j <;> simp [row,zero,bp,cp,low,short,short.le]
  · intro all
    have h (j : Fin 6) := (all j).1
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := (all 5).2 rfl
    change 0≤v 0 at h0
    change 0≤ -v 0 at h1
    change 0≤v 1 at h2
    change 0≤v 2 at h3
    change 0≤v 1+v 2-l at h4
    change 0<1-(v 1+v 2) at h5
    exact ⟨by linarith,h2,h3,by linarith,by linarith⟩

private theorem capRows_edge (B : Module.Basis (Fin 3) ℝ Space) (X U V : Space) (l q : ℝ) (j : Fin 6) :
    capRows B X l (edge U V q) j =
      capRows B X l U j + q*(capRows B X l V j-capRows B X l U j) := by
  have diff : edge U V q-X=(1-q) • (U-X)+q • (V-X) := by unfold edge; module
  fin_cases j <;> simp [capRows,diff] <;> ring

theorem sweptCap_segment_test (velocity X A P : Space)
    (independent : LinearIndependent ℝ ![velocity,A-X,P-X]) (l : ℝ) :
    ∃ pick : Space → Space → ℝ, ∀ U V : Space,
      (∃ q∈Icc (0:ℝ) 1, edge U V q∈sweptCap X A P l) ↔
        pick U V∈Icc (0:ℝ) 1 ∧ edge U V (pick U V)∈sweptCap X A P l := by
  let B := basisOfLinearIndependentOfCardEqFinrank independent (by simp [finrank_euclideanSpace_fin])
  have bv : (B : Fin 3 → Space)=![velocity,A-X,P-X] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have first : B 1=A-X := congrFun bv 1
  have second : B 2=P-X := congrFun bv 2
  let a (U : Space) := capRows B X l U
  let b (U V : Space) (j : Fin 6) := capRows B X l V j-capRows B X l U j
  let flag (j : Fin 6) := decide (j=5)
  refine ⟨fun U V => affineTestParameter (a U) (b U V),?_⟩
  intro U V
  have atParam (q : ℝ) : (q∈Icc (0:ℝ) 1 ∧ edge U V q∈sweptCap X A P l) ↔
      satisfiesAffineRows (a U) (b U V) flag q := by
    rw [sweptCap_coordinates B first second]
    simp only [satisfiesAffineRows,a,b,flag,decide_eq_true_eq,capRows_edge]
  exact (exists_congr atParam).trans ((affine_rows_at_test_parameter (a U) (b U V) flag).trans (atParam _).symm)

namespace MarkedCrossingChart
open OneHole OneHole.Extraction.ProofBlocks
open private planeEdgeClear_iff from Trefoil.MovingFocusFourAttachments
variable {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def labelledCapRegion (e : Bool) : Set Space :=
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  if e then sweptCap X (K.curve E.b) Q C.centralLowerFraction
  else sweptCap X (K.curve E.a) P C.centralLowerFraction

theorem capStripClear_finite_test :
    ∃ (N : Space →L[ℝ] ℝ) (d : ℝ) (hits : Finset ℝ) (pick : Bool → Space → Space → ℝ),
      N≠0 ∧ (∀ s, s∈hits ↔ s∈E.D.retainedParams E.b ∧ N (K.curve s)=d) ∧
      (CapStripClear C ↔ (∀ s∈hits, K.curve s∉C.physicalCapRegion) ∧
        ∀ j∈E.D.sites.erase C.i, ∀ e : Bool,
          let U := K.curve (E.D.cut j).1
          let V := K.curve (E.D.cut j).2
          let q := pick e U V
          q∈Icc (0:ℝ) 1 → edge U V q∉C.labelledCapRegion e) := by
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  let velocity := deriv K.curve E.b
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have atTime : E.b∈Icc E.L E.R :=
    ⟨(E.times.2.1.trans E.times.2.2.1).le,(E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind := E.D.transverse C.i C.site E.b ⟨atTime,C.v,hv,C.w,hw,C.crossing⟩
  obtain ⟨ie,il⟩ := corner_directions_independent A B P Q X velocity hw hv C.crossing rfl ind
  obtain ⟨early,et⟩ := sweptCap_segment_test velocity X A P ie C.centralLowerFraction
  obtain ⟨late,lt⟩ := sweptCap_segment_test velocity X B Q il C.centralLowerFraction
  let pick (e : Bool) := if e then late else early
  have one (U V : Space) (e : Bool) :
      (∃ q∈Icc (0:ℝ) 1, edge U V q∈C.labelledCapRegion e) ↔
        pick e U V∈Icc (0:ℝ) 1 ∧ edge U V (pick e U V)∈C.labelledCapRegion e := by
    cases e
    · exact et U V
    · exact lt U V
  have regions : C.physicalCapRegion=C.labelledCapRegion false ∪ C.labelledCapRegion true := rfl
  have part (e : Bool) : C.labelledCapRegion e⊆C.physicalCapRegion := by
    rw [regions]; cases e
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨N,d,hits,nz,plane,atHit,status⟩ := C.capStripClear_plane_test
  refine ⟨N,d,hits,pick,nz,atHit,status.trans (and_congr_right (fun _ => ?_))⟩
  constructor
  · intro checks j hj e
    dsimp only
    intro inside cap
    have dis := (planeEdgeClear_iff _ _ _ _ _ plane).mp (checks j hj)
    exact disjoint_left.mp dis (part e cap) ⟨_,inside,rfl⟩
  · intro checks j hj
    apply (planeEdgeClear_iff _ _ _ _ _ plane).mpr
    apply disjoint_left.mpr
    rintro x active ⟨q,hq,rfl⟩
    rw [regions] at active
    have reject (e : Bool) (h : edge (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2) q∈C.labelledCapRegion e) : False := by
      obtain ⟨inside,cap⟩ := (one _ _ e).mp ⟨q,hq,h⟩
      exact checks j hj e inside cap
    exact active.elim (reject false) (reject true)

end MarkedCrossingChart
end
end Trefoil.Tangle
