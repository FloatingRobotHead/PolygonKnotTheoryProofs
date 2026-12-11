import TrexagonCompat
import AxisPreservingCaps

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal
noncomputable section

theorem diagonalCornerTrace_eq_asymmetric {X A B : Space} {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    diagonalCornerTrace X (A-X) (B-X) a b=
      asymmetricCorner X A B a b '' Icc (-1:ℝ) 1 := by
  have left : edge X A=(fun r : ℝ => X+r • (A-X)) := by
    funext r
    dsimp [edge]
    module
  have right : edge X B=(fun r : ℝ => X+r • (B-X)) := by
    funext r
    dsimp [edge]
    module
  have cap : edge (edge X A a) (edge X B b)=diagonalCapPoint X (A-X) (B-X) a b := by
    funext r
    dsimp [edge,diagonalCapPoint]
    module
  rw [asymmetricCorner_trace ha hb,cap,left,right]
  rfl

theorem asymmetricCorner_eq_symmetric (X A B : Space) {h : ℝ} (hp : 0<h) :
    asymmetricCorner X A B h h=cornerArc X A B h := by
  have line (x : ℝ) : capLine h h x=h := by
    dsimp [capLine]
    field_simp [hp.ne'] <;> ring
  funext x
  simp only [asymmetricCorner,capProfile,ContinuousMap.coe_mk,line,cornerArc]

theorem diagonalCapSweep_in_triangle {X A B : Space} {a b h : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    (hp : 0<h) (small : h≤min a b) :
    diagonalCapSweep X (A-X) (B-X) a b h⊆capTriangle X A B a b := by
  rintro _ ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
  have ab := linearCapHeight_bounds (small.trans (min_le_left a b)) ht
  have bb := linearCapHeight_bounds (small.trans (min_le_right a b)) ht
  have u0 : 0≤1-u := sub_nonneg.mpr hu.2
  refine ⟨(1-u)*linearCapHeight a h t,u*linearCapHeight b h t,
    mul_nonneg u0 (hp.le.trans ab.1),mul_nonneg hu.1 (hp.le.trans bb.1),?_,rfl⟩
  have one : ((1-u)*linearCapHeight a h t)/a≤1-u := by
    apply (div_le_iff₀ ha.1).mpr
    exact mul_le_mul_of_nonneg_left ab.2 u0
  have two : (u*linearCapHeight b h t)/b≤u := by
    apply (div_le_iff₀ hb.1).mpr
    exact mul_le_mul_of_nonneg_left bb.2 hu.1
  linarith

theorem diagonalCapSweep_avoids_vertices
    (X U V : Space) (p q : Space →L[ℝ] ℝ)
    (pu : p U=1) (pv : p V=0) (qu : q U=0) (qv : q V=1)
    {a b h : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    (hp : 0<h) (small : h≤min a b) :
    X∉diagonalCapSweep X U V a b h ∧
      X+U∉diagonalCapSweep X U V a b h ∧
      X+V∉diagonalCapSweep X U V a b h := by
  have coords (t u : ℝ) :
      p (diagonalCapPoint X U V (linearCapHeight a h t) (linearCapHeight b h t) u-X)=
          (1-u)*linearCapHeight a h t ∧
      q (diagonalCapPoint X U V (linearCapHeight a h t) (linearCapHeight b h t) u-X)=
          u*linearCapHeight b h t := by
    simp [diagonalCapPoint,pu,pv,qu,qv]
  have ab (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :=
    linearCapHeight_bounds (small.trans (min_le_left a b)) ht
  have bb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :=
    linearCapHeight_bounds (small.trans (min_le_right a b)) ht
  constructor
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,eq⟩
    dsimp only at eq ht hu
    have cp := (coords t u).1
    have cq := (coords t u).2
    rw [eq,sub_self,map_zero] at cp cq
    have one := mul_le_mul_of_nonneg_left (ab t ht).1 (sub_nonneg.mpr hu.2)
    have two := mul_le_mul_of_nonneg_left (bb t ht).1 hu.1
    nlinarith
  constructor
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,eq⟩
    dsimp only at eq ht hu
    have cp := (coords t u).1
    rw [eq,add_sub_cancel_left,pu] at cp
    have first := mul_le_mul_of_nonneg_left (ab t ht).2 (sub_nonneg.mpr hu.2)
    have second := mul_nonneg hu.1 ha.1.le
    nlinarith [ha.2]
  · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,eq⟩
    dsimp only at eq ht hu
    have cq := (coords t u).2
    rw [eq,add_sub_cancel_left,qv] at cq
    have first := mul_le_mul_of_nonneg_left (bb t ht).2 hu.1
    have second := mul_le_mul_of_nonneg_right hu.2 hb.1.le
    nlinarith [hb.2]

theorem asymmetric_cap_transport_preserving_axes
    {X A B velocity : Space} {a b h : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    (hp : 0<h) (small : h≤min a b)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X])
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (capTriangle X A B a b) R) :
    ∃δ>0,∃H : Space ≃ₜ Space,
      (∀x∈R,H x=x) ∧
      (∀x∈closedBall X δ,H x=x) ∧ H A=A ∧ H B=B ∧
      H '' (asymmetricCorner X A B a b '' Icc (-1:ℝ) 1)=
        cornerArc X A B h '' Icc (-1:ℝ) 1 ∧
      (∀r : ℝ,∃s : ℝ,H (X+r • (A-X))=X+s • (A-X)) ∧
      (∀r : ℝ,∃s : ℝ,H (X+r • (B-X))=X+s • (B-X)) := by
  obtain ⟨p,q,pu,pv,qu,qv⟩ := corner_coordinate_projections X A B velocity ind
  let K := diagonalCapSweep X (A-X) (B-X) a b h
  have compact : IsCompact K := diagonalCapSweep_compact X (A-X) (B-X) a b h
  obtain ⟨noX,noA,noB⟩ := diagonalCapSweep_avoids_vertices X (A-X) (B-X)
    p q pu pv qu qv ha hb hp small
  have nA : A∉K := by simpa using! noA
  have nB : B∉K := by simpa using! noB
  obtain ⟨d,dp,gap⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds noX)
  have safeBall : Disjoint K (closedBall X (d/2)) := by
    apply Set.disjoint_left.mpr
    intro y inK inBall
    exact gap ((show dist y X≤d/2 from inBall).trans_lt (half_lt_self dp)) inK
  let fixed := (R∪{A,B})∪closedBall X (d/2)
  have fc : IsClosed fixed := (closed.union (isClosed_singleton.union isClosed_singleton)).union isClosed_closedBall
  have safeEndpoints : Disjoint K ({A,B}:Set Space) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hy with rfl|hy
    · exact nA hx
    · exact nB (mem_singleton_iff.mp hy ▸ hx)
  have safe : Disjoint K fixed := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr
      ⟨clear.mono_left (diagonalCapSweep_in_triangle ha hb hp small),safeEndpoints⟩,safeBall⟩
  have inX : X∈fixed := Or.inr (mem_closedBall_self (half_pos dp).le)
  have inA : X+(A-X)∈fixed := by
    apply Or.inl
    exact Or.inr (by simp)
  have inB : X+(B-X)∈fixed := by
    apply Or.inl
    exact Or.inr (by simp)
  obtain ⟨H,fixedH,im,lineA,lineB⟩ := diagonal_corner_transport X (A-X) (B-X)
    p q pu pv qu qv ha hb hp small fc inX inA inB safe
  have hh : h∈Ioo (0:ℝ) 1 := ⟨hp,(small.trans (min_le_left a b)).trans_lt ha.2⟩
  rw [diagonalCornerTrace_eq_asymmetric ha hb,diagonalCornerTrace_eq_asymmetric hh hh,
    asymmetricCorner_eq_symmetric X A B hp] at im
  refine ⟨d/2,half_pos dp,H,fun x hx => fixedH x (Or.inl (Or.inl hx)),
    fun x hx => fixedH x (Or.inr hx),?_,?_,im,lineA,lineB⟩
  · exact fixedH A (Or.inl (Or.inr (by simp)))
  · exact fixedH B (Or.inl (Or.inr (by simp)))

end
end Trefoil.Tangle
