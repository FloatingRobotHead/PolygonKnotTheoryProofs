import TrexagonCompat
import Trefoil.OrientedSmoothing

namespace Trefoil.Tangle
open Set

noncomputable def movingContacts (K : AnalyticKnot) (X A B : Space) (lo hi : ℝ) : Set ℝ :=
  {h | ∃ t ∈ Icc lo hi, ∃ x : ℝ, |x| ≤ h ∧ K.curve t = cornerArc X A B h x}

theorem finite_movingContacts (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (X A B velocity : Space) (lo hi : ℝ)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X]) :
    (movingContacts K X A B lo hi).Finite := by
  let v : Fin 3 → Space := ![velocity,A-X,B-X]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (j : Fin 3) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (basis.coord j)
  have coord (i j : Fin 3) : N j (v i) = if i=j then 1 else 0 := by
    rw [←bv]
    simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have nn : N 0 ≠ 0 := by
    intro h
    have p := coord 0 0
    simp [h] at p
  let tm (t : ℝ) := N 1 (K.curve t-X) + N 2 (K.curve t-X)
  apply ((finite_plane_hits K np (N 0) nn (N 0 X) lo hi).image tm).subset
  rintro h ⟨t,ht,x,hx,hit⟩
  have evaluation (j : Fin 3) : N j (K.curve t-X) =
      ((h-x)/2)*(if (1:Fin 3)=j then 1 else 0) +
      ((h+x)/2)*(if (2:Fin 3)=j then 1 else 0) := by
    have eq : K.curve t-X = ((h-x)/2) • v 1 + ((h+x)/2) • v 2 := by
      rw [hit,cornerArc,max_eq_right hx]
      change X + _ + _ - X = _ + _
      dsimp [v]
      abel
    rw [eq,map_add,map_smul,map_smul]
    simp [coord]
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · have e := evaluation 0
    simpa [map_sub,sub_eq_zero] using! e
  · dsimp [tm]
    rw [evaluation,evaluation]
    simp only [if_pos rfl, if_neg (show (1:Fin 3)≠2 by decide), if_neg (show (2:Fin 3)≠1 by decide),mul_zero,mul_one,add_zero,zero_add]
    simp <;> ring

theorem corner_directions_independent (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A]) :
    LinearIndependent ℝ ![velocity,A-X,P-X] ∧ LinearIndependent ℝ ![velocity,B-X,Q-X] := by
  have scaled (s t : ℝ) (hs : s≠0) (ht : t≠0) :
      LinearIndependent ℝ ![velocity,s • (B-A),t • (Q-P)] := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel
    let d : Fin 3 → ℝ := ![c 0,c 2*t,c 1*s]
    have r : ∑ j, d j • (![velocity,Q-P,B-A] : Fin 3 → Space) j=0 := by
      rw [Fin.sum_univ_three] at rel ⊢
      change c 0 • velocity + (c 2*t) • (Q-P) + (c 1*s) • (B-A)=0
      change c 0 • velocity + c 1 • (s • (B-A)) + c 2 • (t • (Q-P))=0 at rel
      rw [smul_smul,smul_smul] at rel
      simpa only [add_assoc,add_comm,add_left_comm] using! rel
    have z := Fintype.linearIndependent_iff.mp ind d r
    intro j
    fin_cases j
    · exact z 0
    · exact (mul_eq_zero.mp (show c 1*s=0 from z 2)).resolve_right hs
    · exact (mul_eq_zero.mp (show c 2*t=0 from z 1)).resolve_right ht
  have ax : A-X=(-w) • (B-A) := by rw [atR]; unfold edge; module
  have bx : B-X=(1-w) • (B-A) := by rw [atR]; unfold edge; module
  have px : P-X=(-v) • (Q-P) := by rw [atC]; unfold edge; module
  have qx : Q-X=(1-v) • (Q-P) := by rw [atC]; unfold edge; module
  rw [ax,bx,px,qx]
  exact ⟨scaled _ _ (neg_ne_zero.mpr hw.1.ne') (neg_ne_zero.mpr hv.1.ne'),
    scaled _ _ (sub_pos.mpr hw.2).ne' (sub_pos.mpr hv.2).ne'⟩

theorem finite_event_smoothing_contacts {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a L R b : ℝ} (D : ResolvedSweep K a L R) (event : b∈D.events) (lo hi : ℝ) :
    ∃ i ∈ D.sites, ∃ v ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
      let P := K.curve (D.cut i).1
      let Q := K.curve (D.cut i).2
      let X := edge P Q v
      X = edge (K.curve a) (K.curve b) w ∧
      (movingContacts K X (K.curve a) P lo hi ∪
       movingContacts K X (K.curve b) Q lo hi).Finite := by
  obtain ⟨i,hi',hb,v,hv,w,hw,hit⟩ := mem_iUnion₂.mp event
  let P := K.curve (D.cut i).1
  let Q := K.curve (D.cut i).2
  let A := K.curve a
  let B := K.curve b
  let X := edge P Q v
  have atR : X=edge A B w := hit
  have ind := D.transverse i hi' b ⟨hb,v,hv,w,hw,hit⟩
  obtain ⟨left,right⟩ := corner_directions_independent A B P Q X _ hw hv atR rfl ind
  exact ⟨i,hi',v,hv,w,hw,atR,(finite_movingContacts K np X A P _ lo hi left).union
    (finite_movingContacts K np X B Q _ lo hi right)⟩

end Trefoil.Tangle
