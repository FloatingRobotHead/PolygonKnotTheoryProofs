import TrexagonCompat
import NondevelopableCylinderGluing
import GraphRelativeTransport

namespace Trefoil.Nondevelopable.CylinderGluing
open Set GraphMetric
noncomputable section

def assembledTrace {ι κ : Type*} (f : ι → Time → Space)
    (chart : κ → HeightSpace ≃ₜ Space) (lo hi : κ → ℝ)
    (p q : κ → C(Time,ℂ)) : Set Space :=
  (⋃ i, range (f i)) ∪ ⋃ k,
    (range (strand (chart k) (lo k) (hi k) (p k)) ∪
      range (strand (chart k) (lo k) (hi k) (q k)))

theorem image_assembledTrace {ι κ : Type*} (h : Space → Space)
    (f g : ι → Time → Space) (chart : κ → HeightSpace ≃ₜ Space) (lo hi : κ → ℝ)
    (p q P Q : κ → C(Time,ℂ))
    (edges : ∀ i u, h (f i u)=g i u)
    (marks : ∀ k u, h (strand (chart k) (lo k) (hi k) (p k) u)=
        strand (chart k) (lo k) (hi k) (P k) u ∧
      h (strand (chart k) (lo k) (hi k) (q k) u)=
        strand (chart k) (lo k) (hi k) (Q k) u) :
    h '' assembledTrace f chart lo hi p q=assembledTrace g chart lo hi P Q := by
  unfold assembledTrace
  rw [image_union,image_iUnion,image_iUnion]
  congr 1
  · apply iUnion_congr
    intro i
    rw [←range_comp]
    apply congrArg range
    funext u
    exact edges i u
  · apply iUnion_congr
    intro k
    rw [image_union,←range_comp,←range_comp]
    congr 1
    · apply congrArg range; funext u; exact (marks k u).1
    · apply congrArg range; funext u; exact (marks k u).2

theorem glue_finite_cylinders {ι κ : Type*} [Fintype κ]
    (f : ι → Time → Space) (chart : κ → HeightSpace ≃ₜ Space)
    (lo hi : κ → ℝ) (gap : ∀ k, lo k<hi k)
    (apart : Pairwise (fun i j => Disjoint (closedCylinder (chart i) (lo i) (hi i))
      (closedCylinder (chart j) (lo j) (hi j))))
    (graphMetric : EdgeMetric f)
    (faceMetric : FaceMetric f (fun k => closedCylinder (chart k) (lo k) (hi k)))
    {η : ℝ} (hp : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (C : Time → Space ≃ₜ Space),
      Continuous (fun z : Time × Space => C z.1 z.2) →
      Continuous (fun z : Time × Space => (C z.1).symm z.2) →
      (∀ x, C 0 x=x) → ∀ (g : ι → Time → Space),
      let residual := fun i s => (C 1).symm (g i s)
      (∀ i s, ‖residual i s-f i s‖≤δ) →
      (∀ i (s t : Time), dist (residual i s-f i s) (residual i t-f i t)≤δ*|(s:ℝ)-t|) →
      (∀ i j s t, f i s=f j t → residual i s=residual j t) →
      (∀ i (e : Time), e=0 ∨ e=1 → ∀ k,
        f i e∈closedCylinder (chart k) (lo k) (hi k) → residual i e=f i e) →
      ∀ (p₀ q₀ p q P Q : κ → C(Time,ℂ)),
      (∀ k u, ‖p₀ k u‖≤1 ∧ ‖q₀ k u‖≤1) →
      (∀ k u, ‖p k u‖≤1 ∧ ‖q k u‖≤1) →
      (∀ k u, C 1 (strand (chart k) (lo k) (hi k) (p₀ k) u)=
          strand (chart k) (lo k) (hi k) (p k) u ∧
        C 1 (strand (chart k) (lo k) (hi k) (q₀ k) u)=
          strand (chart k) (lo k) (hi k) (q k) u) →
      (∀ k, Tangle.Relative (p k) (q k) (P k) (Q k) {0,1}) →
      (∀ i u k, g i u∉openCylinder (chart k) (lo k) (hi k)) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ i u, H 1 (f i u)=g i u) ∧
        (∀ k u, H 1 (strand (chart k) (lo k) (hi k) (p₀ k) u)=
            strand (chart k) (lo k) (hi k) (P k) u ∧
          H 1 (strand (chart k) (lo k) (hi k) (q₀ k) u)=
            strand (chart k) (lo k) (hi k) (Q k) u) ∧
        H 1 '' assembledTrace f chart lo hi p₀ q₀=assembledTrace g chart lo hi P Q := by
  obtain ⟨δ,dp,extend⟩ := extend_prescribed_region_motion f
    (fun k => closedCylinder (chart k) (lo k) (hi k)) graphMetric faceMetric hp
  refine ⟨δ,dp,?_⟩
  intro C cc ci startC g residual uniform variation glue endpoints p₀ q₀ p q P Q
    inside₀ inside collar relative outside
  obtain ⟨E,ec,ei,startE,on_region,on_edge,_⟩ :=
    extend C cc ci startC g uniform variation glue endpoints
  let exterior : Set Space := ⋃ i, range (g i)
  have exterior_outside (x : Space) (hx : x∈exterior) (k : κ) :
      x∉openCylinder (chart k) (lo k) (hi k) := by
    obtain ⟨i,u,rfl⟩ := mem_iUnion.mp hx
    exact outside i u k
  obtain ⟨J,jc,ji,startJ,fixed,local_moves,_⟩ := finite_relative_cylinder_motion
    chart lo hi gap apart p q P Q inside relative exterior exterior_outside
  let H (t : Time) := (E t).trans (J t)
  have val (t : Time) (x : Space) : H t x=J t (E t x) := rfl
  have edge (i : ι) (u : Time) : H 1 (f i u)=g i u := by
    rw [val,on_edge]
    exact fixed 1 (g i u) (mem_iUnion.mpr ⟨i,mem_range_self u⟩)
  have marks (k : κ) (u : Time) :
      H 1 (strand (chart k) (lo k) (hi k) (p₀ k) u)=strand (chart k) (lo k) (hi k) (P k) u ∧
      H 1 (strand (chart k) (lo k) (hi k) (q₀ k) u)=strand (chart k) (lo k) (hi k) (Q k) u := by
    have left_mem := strand_mem_closedCylinder (chart k) (gap k) (p₀ k) u (inside₀ k u).1
    have right_mem := strand_mem_closedCylinder (chart k) (gap k) (q₀ k) u (inside₀ k u).2
    rw [val,on_region 1 _ (mem_iUnion.mpr ⟨k,left_mem⟩),(collar k u).1,
      val,on_region 1 _ (mem_iUnion.mpr ⟨k,right_mem⟩),(collar k u).2]
    exact local_moves k u
  refine ⟨H,jc.comp (continuous_fst.prodMk ec),ei.comp (continuous_fst.prodMk ji),?_,edge,marks,?_⟩
  · intro x; rw [val,startE,startJ]
  · exact image_assembledTrace (H 1) f g chart lo hi p₀ q₀ P Q edge marks

end
end Trefoil.Nondevelopable.CylinderGluing
