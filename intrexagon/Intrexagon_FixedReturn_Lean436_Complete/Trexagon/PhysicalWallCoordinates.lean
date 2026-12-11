import TrexagonCompat
import PhysicalWallRooms
import AlignedSpectatorClearance

namespace Trefoil.PhysicalWall
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology

noncomputable def tube (K : AnalyticKnot) (a t : ℝ) (I : Set ℝ) (eps : ℝ) : Set Space :=
  (fun v : Space => v+K.curve t) '' cthickening eps (sites K a t I)

@[simp] theorem mem_tube {K : AnalyticKnot} {a t eps : ℝ} {I : Set ℝ} {v : Space} :
    v ∈ tube K a t I eps ↔ v-K.curve t ∈ cthickening eps (sites K a t I) := by
  constructor
  · rintro ⟨w,hw,rfl⟩; simpa using! hw
  · intro h; exact ⟨v-K.curve t,h,sub_add_cancel ..⟩

theorem tube_compact (K : AnalyticKnot) (a t : ℝ) (I : Set ℝ) (eps : ℝ) :
    IsCompact (tube K a t I eps) :=
  (finite_sites K a t I).isCompact.cthickening.image (continuous_id.add continuous_const)

private theorem recenter_sweep (v c : Space) {S T : Set Space} (inc : ∀ x∈S,x-v∈T)
    {y : Space} (hy : y∈AlignedCut.sweep c S) : y-v∈sweep (c-v) T := by
  obtain ⟨r,hr,x,hx,rfl⟩ := hy
  exact ⟨r,hr,x-v,inc x hx,by module⟩

theorem actual_protection {K : AnalyticKnot} {a t p eps : ℝ} {z : Marks}
    (h : Protected K a t p eps z) :
    let B := tube K a t (Ico 0 p) eps
    let C := tube K a t (Ioc p 1) eps
    Disjoint (AlignedCut.sweep (K.curve z.2.2) B) (closedArc K z.1.1 z.1.2 ∪ C) ∧
    Disjoint (AlignedCut.sweep (K.curve z.2.2) (closedArc K z.2.1 z.2.2)) C := by
  constructor
  · apply disjoint_left.mpr
    rintro x hx hc
    apply disjoint_left.mp h.1 (recenter_sweep _ _ (fun _ hx => mem_tube.mp hx) hx)
    rcases hc with left|right
    · exact Or.inl ⟨x,left,rfl⟩
    · exact Or.inr (mem_tube.mp right)
  · apply disjoint_left.mpr
    rintro x hx hc
    apply disjoint_left.mp h.2 _ (mem_tube.mp hc)
    exact recenter_sweep (K.curve t) (K.curve z.2.2) (T:=privateArc K t z.2) (fun v hv => ⟨v,hv,rfl⟩) hx

theorem actual_spectator_rooms {K : AnalyticKnot} {a t i p ρ eps : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (hi : i∈physicalSites K a t) {E : Event K}
    (h : LocalizedLoss K a t i ρ E) (small : ρ≤eps)
    (order : Aligned (source K a t) (axis K a t))
    (cut : K.curve i-K.curve t=p • axis K a t) :
    ∀ j∈E.D.sites,
      (i < j → E.D.room j ⊆ tube K a t (Ico 0 p) eps) ∧
      (j < i → E.D.room j ⊆ tube K a t (Ioc p 1) eps) := by
  intro j hj
  obtain ⟨left,right⟩ := localized_spectator_rooms ha hi h small order cut j hj
  exact ⟨fun lt v hv => mem_tube.mpr (left lt ⟨v,hv,rfl⟩),
    fun lt v hv => mem_tube.mpr (right lt ⟨v,hv,rfl⟩)⟩

end Trefoil.PhysicalWall
