import TrexagonCompat
import NondevelopableWallMetric
import RegularGraphTransport

namespace Trefoil.Nondevelopable
open Set Filter GraphMetric OneHole.Extraction
open scoped Topology NNReal
noncomputable section
open private affine_mem affine_injective from NondevelopableWallMetric

noncomputable def lineEdge (P Q : Space) (s : ℝ) : Space := P+s • (Q-P)

private theorem affine_at_left {z : ℝ×ℝ} {a : ℝ} (order : z.1<z.2)
    (inside : a≤z.1) (s : Time) (eq : z.1+(s:ℝ)*(z.2-z.1)=a) :
    z.1=a ∧ s=0 := by
  have nonneg := mul_nonneg s.property.1 (sub_pos.mpr order).le
  have za : z.1=a := by linarith
  refine ⟨za,Subtype.ext ?_⟩
  exact (mul_eq_zero.mp (by linarith : (s:ℝ)*(z.2-z.1)=0)).resolve_right
    (sub_pos.mpr order).ne'

private theorem affine_at_right {z : ℝ×ℝ} {b : ℝ} (order : z.1<z.2)
    (inside : z.2≤b) (s : Time) (eq : z.1+(s:ℝ)*(z.2-z.1)=b) :
    z.2=b ∧ s=1 := by
  have bound := mul_le_mul_of_nonneg_right s.property.2 (sub_pos.mpr order).le
  have zb : z.2=b := by linarith
  refine ⟨zb,Subtype.ext ?_⟩
  have mul : ((s:ℝ)-1)*(z.2-z.1)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_right (sub_pos.mpr order).ne')

namespace WallData
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

include F in

theorem exterior_coincidence {s q : ℝ} (hs : s∈Icc a d)
    (hq : q∈Icc (0:ℝ) 1) (removed : s∉physicalSites K a d)
    (eq : K.curve s=edge (K.curve a) (K.curve d) q) :
    (s=a ∧ q=0) ∨ (s=d ∧ q=1) := by
  have axis : K.curve d-K.curve a≠0 := F.independent.ne_zero 0
  by_cases q0 : q=0
  · left
    exact ⟨F.source_injOn hs ⟨le_rfl,hs.1.trans hs.2⟩
      (by simpa [q0,edge] using! eq),q0⟩
  by_cases q1 : q=1
  · right
    exact ⟨F.source_injOn hs ⟨hs.1.trans hs.2,le_rfl⟩
      (by simpa [q1,edge] using! eq),q1⟩
  have proper : q∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hq.1 (Ne.symm q0),lt_of_le_of_ne hq.2 q1⟩
  have sa : s≠a := by
    intro same
    have z : q • (K.curve d-K.curve a)=0 := by
      rw [same] at eq
      have h : edge (K.curve a) (K.curve d) q=K.curve a+
          q • (K.curve d-K.curve a) := by dsimp [edge]; module
      rw [h] at eq
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    exact q0 ((smul_eq_zero.mp z).resolve_right axis)
  have sd : s≠d := by
    intro same
    have z : (q-1) • (K.curve d-K.curve a)=0 := by
      rw [same] at eq
      have h : edge (K.curve a) (K.curve d) q-K.curve d=
          (q-1) • (K.curve d-K.curve a) := by dsimp [edge]; module
      rw [←h,←eq,sub_self]
    exact q1 (sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right axis))
  exact (removed ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm sa),lt_of_le_of_ne hs.2 sd⟩,
    q,proper,eq⟩).elim

theorem exterior_coincidences_match {ι κ : Type*}
    (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ)
    (source_order : ∀ i, (S i).1<(S i).2)
    (source_inside : ∀ i, a≤(S i).1 ∧ (S i).2≤d)
    (source_apart : Pairwise (fun i j => Disjoint (Icc (S i).1 (S i).2) (Icc (S j).1 (S j).2)))
    (source_removed : ∀ i, Disjoint (Icc (S i).1 (S i).2) (physicalSites K a d))
    (return_order : ∀ j, (R j).1<(R j).2)
    (return_inside : ∀ j, 0≤(R j).1 ∧ (R j).2≤1)
    (return_apart : Pairwise (fun i j => Disjoint (Icc (R i).1 (R i).2) (Icc (R j).1 (R j).2)))
    (S' : ι → ℝ×ℝ) (P Q : κ → Space)
    (left : ∀ i j, (S i).1=a → (R j).1=0 → K.curve (S' i).1=P j)
    (right : ∀ i j, (S i).2=d → (R j).2=1 → K.curve (S' i).2=Q j) :
    ∀ i j (s t : Time),
      Sum.elim (fun i => sourceEdge K (S i) s) (fun j => F.chordPiece (R j) s) i =
        Sum.elim (fun i => sourceEdge K (S i) t) (fun j => F.chordPiece (R j) t) j →
      Sum.elim (fun i => sourceEdge K (S' i) s) (fun j => lineEdge (P j) (Q j) s) i =
        Sum.elim (fun i => sourceEdge K (S' i) t) (fun j => lineEdge (P j) (Q j) t) j := by
  have src (i) (s : Time) : (S i).1+(s:ℝ)*((S i).2-(S i).1)∈Icc a d :=
    ⟨(source_inside i).1.trans (affine_mem (source_order i) s).1,
      (affine_mem (source_order i) s).2.trans (source_inside i).2⟩
  have ret (j) (t : Time) : (R j).1+(t:ℝ)*((R j).2-(R j).1)∈Icc (0:ℝ) 1 :=
    ⟨(return_inside j).1.trans (affine_mem (return_order j) t).1,
      (affine_mem (return_order j) t).2.trans (return_inside j).2⟩
  have mixed (i : ι) (j : κ) (s t : Time)
      (same : sourceEdge K (S i) s=F.chordPiece (R j) t) :
      sourceEdge K (S' i) s=lineEdge (P j) (Q j) t := by
    have hit : K.curve ((S i).1+(s:ℝ)*((S i).2-(S i).1)) =
        edge (K.curve a) (K.curve d) ((R j).1+(t:ℝ)*((R j).2-(R j).1)) := by
      simpa only [sourceEdge,chordPiece,returnEdge_eq] using! same
    have removed := fun h => disjoint_left.mp (source_removed i)
      (affine_mem (source_order i) s) h
    rcases F.exterior_coincidence (src i s) (ret j t) removed hit with ⟨sa,qa⟩|⟨sd,qd⟩
    · obtain ⟨se,s0⟩ := affine_at_left (source_order i) (source_inside i).1 s sa
      obtain ⟨re,t0⟩ := affine_at_left (return_order j) (return_inside j).1 t qa
      subst s; subst t
      simpa [sourceEdge,lineEdge] using! left i j se re
    · obtain ⟨se,s1⟩ := affine_at_right (source_order i) (source_inside i).2 s sd
      obtain ⟨re,t1⟩ := affine_at_right (return_order j) (return_inside j).2 t qd
      subst s; subst t
      simpa [sourceEdge,lineEdge] using! right i j se re
  intro i j s t same
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have eq := F.source_injOn (src i s) (src j t) same
      by_cases ij : i=j
      · subst j
        have st := affine_injective (source_order i) eq
        subst t; rfl
      · exact (disjoint_left.mp (source_apart ij) (affine_mem (source_order i) s)
          (by rw [eq]; exact affine_mem (source_order j) t)).elim
    | inr j => exact mixed i j s t same
  | inr i =>
    cases j with
    | inl j => exact (mixed j i t s same.symm).symm
    | inr j =>
      have eq : (R i).1+(s:ℝ)*((R i).2-(R i).1)=
          (R j).1+(t:ℝ)*((R j).2-(R j).1) :=
        smul_left_injective ℝ (F.independent.ne_zero 0) (add_left_cancel same)
      by_cases ij : i=j
      · subst j
        have st := affine_injective (return_order i) eq
        subst t; rfl
      · exact (disjoint_left.mp (return_apart ij) (affine_mem (return_order i) s)
          (by rw [eq]; exact affine_mem (return_order j) t)).elim

theorem chordPiece_as_lineEdge (R : ℝ×ℝ) (s : ℝ) :
    F.chordPiece R s=lineEdge (edge (K.curve a) (K.curve d) R.1)
      (edge (K.curve a) (K.curve d) R.2) s := by
  dsimp [chordPiece,GraphMetric.returnEdge,lineEdge,edge]
  module

theorem bounded_exterior_transport {ι κ W : Type*} [Finite ι] [Finite κ]
    [TopologicalSpace W] (z : W)
    (S : ι → ℝ×ℝ) (R : κ → ℝ×ℝ)
    (source_order : ∀ i, (S i).1<(S i).2)
    (source_inside : ∀ i, a≤(S i).1 ∧ (S i).2≤d)
    (source_apart : Pairwise (fun i j => Disjoint (Icc (S i).1 (S i).2) (Icc (S j).1 (S j).2)))
    (source_removed : ∀ i, Disjoint (Icc (S i).1 (S i).2) (physicalSites K a d))
    (return_order : ∀ j, (R j).1<(R j).2)
    (return_inside : ∀ j, 0≤(R j).1 ∧ (R j).2≤1)
    (return_apart : Pairwise (fun i j => Disjoint (Icc (R i).1 (R i).2) (Icc (R j).1 (R j).2)))
    (S' : W → ι → ℝ×ℝ) (P Q : W → κ → Space)
    (cs : ∀ i, Continuous (fun w => S' w i))
    (cp : ∀ j, Continuous (fun w => P w j))
    (cq : ∀ j, Continuous (fun w => Q w j))
    (source_base : ∀ i, S' z i=S i)
    (left_base : ∀ j, P z j=edge (K.curve a) (K.curve d) (R j).1)
    (right_base : ∀ j, Q z j=edge (K.curve a) (K.curve d) (R j).2)
    (attachments : ∀ᶠ w in 𝓝 z,
      (∀ i j, (S i).1=a → (R j).1=0 → K.curve (S' w i).1=P w j) ∧
      (∀ i j, (S i).2=d → (R j).2=1 → K.curve (S' w i).2=Q w j))
    {η : ℝ} (hp : 0<η) :
    ∀ᶠ w in 𝓝 z, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun p : Time×Space => H p.1 p.2) ∧
      Continuous (fun p : Time×Space => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
      (∀ i (s : Time), H 1 (sourceEdge K (S i) s)=sourceEdge K (S' w i) s) ∧
      (∀ j (s : Time), H 1 (F.chordPiece (R j) s)=lineEdge (P w j) (Q w j) s) := by
  let f (w : W) : ι ⊕ κ → ℝ → Space := Sum.elim
    (fun i => sourceEdge K (S' w i)) (fun j => lineEdge (P w j) (Q w j))
  let v (w : W) : ι ⊕ κ → ℝ → Space := Sum.elim
    (fun i => sourceEdgeDerivative K (S' w i)) (fun j _ => Q w j-P w j)
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have cd := (K.analytic.contDiff (n:=1)).continuous_deriv le_rfl
  have cf (i : ι ⊕ κ) : Continuous (fun p : W×ℝ => f p.1 i p.2) := by
    cases i with
    | inl i =>
      have marks := (cs i).comp (continuous_fst : Continuous (Prod.fst : W×ℝ → W))
      dsimp [f,sourceEdge]; fun_prop
    | inr j =>
      have pp := (cp j).comp (continuous_fst : Continuous (Prod.fst : W×ℝ → W))
      have qq := (cq j).comp (continuous_fst : Continuous (Prod.fst : W×ℝ → W))
      dsimp [f,lineEdge]; fun_prop
  have cv (i : ι ⊕ κ) : Continuous (fun p : W×ℝ => v p.1 i p.2) := by
    cases i with
    | inl i =>
      have marks := (cs i).comp (continuous_fst : Continuous (Prod.fst : W×ℝ → W))
      dsimp [v,sourceEdgeDerivative]; fun_prop
    | inr j => exact ((cq j).sub (cp j)).comp continuous_fst
  have derivative (w i s) : HasDerivAt (f w i) (v w i s) s := by
    cases i with
    | inl i => exact (sourcePiece_strict_derivative (K:=K) (S' w i) s).hasDerivAt
    | inr j =>
      change HasDerivAt (fun s : ℝ => P w j+s • (Q w j-P w j)) _ s
      simpa only [one_smul,id_eq] using!
        ((hasDerivAt_id s).smul_const (Q w j-P w j)).const_add (P w j)
  have base_eq (k : ι ⊕ κ) (s : ℝ) : f z k s=Sum.elim
      (fun i => sourceEdge K (S i) s) (fun j => F.chordPiece (R j) s) k := by
    cases k with
    | inl i => simp only [f,Sum.elim_inl,source_base]
    | inr j => simp only [f,Sum.elim_inr,left_base,right_base,F.chordPiece_as_lineEdge]
  have metric : EdgeMetric (fun i (s : Time) => f z i s) := by
    simpa only [base_eq] using! F.exterior_edgeMetric S R source_order source_inside
      source_apart return_order return_inside return_apart
  have matched : ∀ᶠ w in 𝓝 z, ∀ i j (s t : Time),
      f z i s=f z j t → f w i s=f w j t := by
    filter_upwards [attachments] with w hw
    intro i j s t eq
    rw [base_eq,base_eq] at eq
    have result := F.exterior_coincidences_match S R
      source_order source_inside source_apart source_removed return_order
      return_inside return_apart (S' w) (P w) (Q w) hw.1 hw.2 i j s t eq
    cases i <;> cases j <;> exact result
  filter_upwards [bounded_c1_graph_transport f v cf cv derivative z metric matched hp]
    with w hw
  obtain ⟨H,forward,backward,start,small,move⟩ := hw
  refine ⟨H,forward,backward,start,small,?_,?_⟩
  · intro i s
    simpa only [base_eq,Sum.elim_inl,f] using! move (Sum.inl i) s
  · intro j s
    simpa only [base_eq,Sum.elim_inr,f] using! move (Sum.inr j) s

end WallData
end
end Trefoil.Nondevelopable
