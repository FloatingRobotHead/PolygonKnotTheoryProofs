import TrexagonCompat
import GraphMetricRegular
import GraphEdgeVariation
import NondevelopableSites

namespace Trefoil.Nondevelopable
open Set Filter GraphMetric OneHole.Extraction
open scoped Topology
noncomputable section

namespace WallData
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem tangent_axis_independent {s p l : ℝ} (nz : l≠0)
    (tan : TangentAt K (K.curve d-K.curve a) F.U F.W s p l)
    (u w : ℝ) (zero : u • deriv K.curve s - w • (K.curve d-K.curve a)=0) :
    u=0 ∧ w=0 := by
  obtain ⟨v,tan⟩ := tan
  have relation : ∑ j : Fin 3, (![u*v-w,u*l,u*l*p] : Fin 3 → ℝ) j •
      (![K.curve d-K.curve a,F.U,F.W] : Fin 3 → Space) j = 0 := by
    simp only [Fin.sum_univ_three]
    change (u*v-w) • (K.curve d-K.curve a) + (u*l) • F.U + (u*l*p) • F.W=0
    rw [tan] at zero
    convert! zero using 1; module
  have coeff := Fintype.linearIndependent_iff.mp F.independent _ relation
  have ul : u*l=0 := coeff 1
  have uz : u=0 := (mul_eq_zero.mp ul).resolve_right nz
  refine ⟨uz,?_⟩
  simpa [uz] using! coeff 0

include F in

theorem source_injOn : InjOn K.curve (Icc a d) := by
  intro s hs t ht same
  rcases lt_trichotomy s t with lt | eq | gt
  · exact False.elim ((distinct_in_turn K F.anchor hs.1 lt (ht.2.trans_lt F.turn)) same.symm)
  · exact eq
  · exact False.elim ((distinct_in_turn K F.anchor ht.1 gt (hs.2.trans_lt F.turn)) same)

include F in

theorem source_return_transverse {s q : ℝ}
    (hs : s∈Icc a d) (hq : q∈Icc (0:ℝ) 1)
    (hit : K.curve s=edge (K.curve a) (K.curve d) q)
    (u w : ℝ) (zero : u • deriv K.curve s - w • (K.curve d-K.curve a)=0) :
    u=0 ∧ w=0 := by
  by_cases sa : s=a
  · subst s
    exact F.tangent_axis_independent F.anchorNonzero F.anchorTangent u w zero
  by_cases sd : s=d
  · subst s
    exact F.tangent_axis_independent F.endNonzero F.endTangent u w zero
  have source : s∈Ioo a d := ⟨lt_of_le_of_ne hs.1 (Ne.symm sa),lt_of_le_of_ne hs.2 sd⟩
  have q0 : q≠0 := by
    intro eq
    have image : K.curve s=K.curve a := by simpa [eq,edge] using! hit
    exact sa (F.source_injOn hs ⟨le_rfl,hs.1.trans hs.2⟩ image)
  have q1 : q≠1 := by
    intro eq
    have image : K.curve s=K.curve d := by simpa [eq,edge] using! hit
    exact sd (F.source_injOn hs ⟨hs.1.trans hs.2,le_rfl⟩ image)
  have site : s∈physicalSites K a d :=
    ⟨source,q,⟨lt_of_le_of_ne hq.1 (Ne.symm q0),lt_of_le_of_ne hq.2 q1⟩,hit⟩
  exact F.tangent_axis_independent (F.nonzero s site) (F.tangent s site) u w zero

noncomputable def chordPiece (_F : WallData K a d) (z : ℝ×ℝ) (s : ℝ) : Space :=
  GraphMetric.returnEdge K (a,d) (z.1+s*(z.2-z.1))

theorem chordPiece_strict_derivative (z : ℝ×ℝ) (s : ℝ) :
    HasStrictDerivAt (F.chordPiece z) ((z.2-z.1) • (K.curve d-K.curve a)) s := by
  have param : HasStrictDerivAt (fun v : ℝ => z.1+v*(z.2-z.1)) (z.2-z.1) s :=
    by simpa using! ((hasStrictDerivAt_id s).mul_const (z.2-z.1)).const_add z.1
  exact (param.smul_const (K.curve d-K.curve a)).const_add (K.curve a)

theorem sourcePiece_strict_derivative (z : ℝ×ℝ) (s : ℝ) :
    HasStrictDerivAt (sourceEdge K z) (sourceEdgeDerivative K z s) s := by
  have param : HasStrictDerivAt (fun v : ℝ => z.1+v*(z.2-z.1)) (z.2-z.1) s :=
    by simpa using! ((hasStrictDerivAt_id s).mul_const (z.2-z.1)).const_add z.1
  exact ((K.analytic.contDiff (n:=1)).contDiffAt.hasStrictDerivAt_deriv (by norm_num)).scomp s param

private theorem affine_mem {z : ℝ×ℝ} (order : z.1<z.2) (s : Time) :
    z.1+(s:ℝ)*(z.2-z.1)∈Icc z.1 z.2 := by
  constructor <;> nlinarith [s.property.1,s.property.2]

private theorem affine_injective {z : ℝ×ℝ} (order : z.1<z.2) :
    Function.Injective (fun s : Time => z.1+(s:ℝ)*(z.2-z.1)) := by
  intro s t eq
  apply Subtype.ext
  exact (mul_right_cancel₀ (sub_pos.mpr order).ne' (add_left_cancel eq))

theorem exterior_edgeMetric {ι κ : Type*} [Finite ι] [Finite κ]
    (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ)
    (source_order : ∀ i, (S i).1 < (S i).2)
    (source_inside : ∀ i, a ≤ (S i).1 ∧ (S i).2 ≤ d)
    (source_apart : Pairwise (fun i j => Disjoint (Icc (S i).1 (S i).2) (Icc (S j).1 (S j).2)))
    (return_order : ∀ i, (R i).1 < (R i).2)
    (return_inside : ∀ i, 0 ≤ (R i).1 ∧ (R i).2 ≤ 1)
    (return_apart : Pairwise (fun i j => Disjoint (Icc (R i).1 (R i).2) (Icc (R j).1 (R j).2))) :
    EdgeMetric (fun k (s : Time) => Sum.elim
      (fun i => sourceEdge K (S i) s) (fun j => F.chordPiece (R j) s) k) := by
  classical
  let f : ι ⊕ κ → ℝ → Space := Sum.elim (fun i => sourceEdge K (S i))
    (fun j => F.chordPiece (R j))
  let v : ι ⊕ κ → Time → Space := Sum.elim
    (fun i s => sourceEdgeDerivative K (S i) s)
    (fun j _ => ((R j).2-(R j).1) • (K.curve d-K.curve a))
  have axis_nonzero : K.curve d-K.curve a≠0 := F.independent.ne_zero 0
  have src (i : ι) (s : Time) :
      (S i).1+(s:ℝ)*((S i).2-(S i).1) ∈ Icc a d :=
    ⟨(source_inside i).1.trans (affine_mem (source_order i) s).1,
      (affine_mem (source_order i) s).2.trans (source_inside i).2⟩
  have ret (i : κ) (s : Time) :
      (R i).1+(s:ℝ)*((R i).2-(R i).1) ∈ Icc (0:ℝ) 1 :=
    ⟨(return_inside i).1.trans (affine_mem (return_order i) s).1,
      (affine_mem (return_order i) s).2.trans (return_inside i).2⟩
  have chord_eq (i j : κ) (s t : Time)
      (same : F.chordPiece (R i) s=F.chordPiece (R j) t) :
      (R i).1+(s:ℝ)*((R i).2-(R i).1) = (R j).1+(t:ℝ)*((R j).2-(R j).1) := by
    exact smul_left_injective ℝ axis_nonzero (add_left_cancel same)
  have mixed (i : ι) (j : κ) (s t : Time)
      (same : sourceEdge K (S i) s=F.chordPiece (R j) t)
      (u w : ℝ)
      (zero : u • sourceEdgeDerivative K (S i) s -
        w • (((R j).2-(R j).1) • (K.curve d-K.curve a))=0) : u=0 ∧ w=0 := by
    have hit : K.curve ((S i).1+(s:ℝ)*((S i).2-(S i).1)) =
        edge (K.curve a) (K.curve d) ((R j).1+(t:ℝ)*((R j).2-(R j).1)) := by
      simpa only [sourceEdge,chordPiece,GraphMetric.returnEdge_eq] using! same
    have scaled : (u*((S i).2-(S i).1)) •
        deriv K.curve ((S i).1+(s:ℝ)*((S i).2-(S i).1)) -
        (w*((R j).2-(R j).1)) • (K.curve d-K.curve a)=0 := by
      simpa only [sourceEdgeDerivative,smul_smul] using! zero
    obtain ⟨us,wr⟩ := F.source_return_transverse (src i s) (ret j t) hit _ _ scaled
    exact ⟨(mul_eq_zero.mp us).resolve_right (sub_pos.mpr (source_order i)).ne',
      (mul_eq_zero.mp wr).resolve_right (sub_pos.mpr (return_order j)).ne'⟩
  have expression : (fun k (s : Time) => Sum.elim
      (fun i => sourceEdge K (S i) s) (fun j => F.chordPiece (R j) s) k) =
      (fun i (s : Time) => f i s) := by
    funext k s
    cases k <;> rfl
  rw [expression]
  apply edgeMetric_of_regular_transverse f v
  · intro i s
    cases i with
    | inl i => exact sourcePiece_strict_derivative (S i) s
    | inr j => exact F.chordPiece_strict_derivative (R j) s
  · intro i s
    cases i with
    | inl i => exact smul_ne_zero (sub_pos.mpr (source_order i)).ne' (K.regular _)
    | inr j => exact smul_ne_zero (sub_pos.mpr (return_order j)).ne' axis_nonzero
  · intro i s t same
    cases i with
    | inl i =>
      exact affine_injective (source_order i)
        (F.source_injOn (src i s) (src i t) same)
    | inr j => exact affine_injective (return_order j) (chord_eq j j s t same)
  · intro i j different s t same u w zero
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have ne : i≠j := fun eq => different (congrArg Sum.inl eq)
        have equal := F.source_injOn (src i s) (src j t) same
        exact False.elim (disjoint_left.mp (source_apart ne)
          (affine_mem (source_order i) s) (by rw [equal]; exact affine_mem (source_order j) t))
      | inr j => exact mixed i j s t same u w zero
    | inr i =>
      cases j with
      | inl j =>
        have reverse : w • sourceEdgeDerivative K (S j) t -
            u • (((R i).2-(R i).1) • (K.curve d-K.curve a))=0 := by
          exact sub_eq_zero.mpr (sub_eq_zero.mp zero).symm
        exact (mixed j i t s same.symm w u reverse).symm
      | inr j =>
        have ne : i≠j := fun eq => different (congrArg Sum.inr eq)
        have equal := chord_eq i j s t same
        exact False.elim (disjoint_left.mp (return_apart ne)
          (affine_mem (return_order i) s) (by rw [equal]; exact affine_mem (return_order j) t))

end WallData
end
end Trefoil.Nondevelopable
