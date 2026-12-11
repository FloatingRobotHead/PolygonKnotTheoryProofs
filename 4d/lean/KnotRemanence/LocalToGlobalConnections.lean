module

public import KnotRemanence.PrescribedEndpoints
public import Mathlib.Topology.Connected.Basic

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

/-- Local connections among dense good points extend across a connected open
cover. Only finite transitivity is used; no limiting path is introduced. -/
theorem connected_dense_local_relation {X : Type*} [TopologicalSpace X]
    (D G : Set X) (hD : IsPreconnected D) (hG : Dense G)
    (R : X → X → Prop) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hloc : ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧
      ∀ a ∈ V, a ∈ G → ∀ b ∈ V, b ∈ G → R a b)
    (u v : X) (hu : u ∈ D) (hv : v ∈ D) (hug : u ∈ G) (hvg : v ∈ G) : R u v := by
  choose V ho hx hsub hrel using fun x : D => hloc x.val x.property
  have hex (x : D) : ∃ p, p ∈ V x ∧ p ∈ G :=
    hG.inter_open_nonempty (V x) (ho x) ⟨x.val,hx x⟩
  choose p hpV hpG using hex
  let A : Set X := ⋃ x : D, ⋃ (_ : R u (p x)), V x
  let B : Set X := ⋃ x : D, ⋃ (_ : ¬ R u (p x)), V x
  have hA : IsOpen A := isOpen_iUnion (fun x => isOpen_iUnion (fun _ => ho x))
  have hB : IsOpen B := isOpen_iUnion (fun x => isOpen_iUnion (fun _ => ho x))
  have hab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hzA hzB
    obtain ⟨x,hzx⟩ := mem_iUnion.mp hzA
    obtain ⟨hrx,hzx⟩ := mem_iUnion.mp hzx
    obtain ⟨y,hzy⟩ := mem_iUnion.mp hzB
    obtain ⟨hry,hzy⟩ := mem_iUnion.mp hzy
    obtain ⟨w,hw,hg⟩ := hG.inter_open_nonempty (V x ∩ V y) ((ho x).inter (ho y)) ⟨z,hzx,hzy⟩
    exact hry (htrans hrx (htrans (hrel x (p x) (hpV x) (hpG x) w hw.1 hg)
      (hrel y w hw.2 hg (p y) (hpV y) (hpG y))))
  have hcover : D ⊆ A ∪ B := by
    intro x hxD
    by_cases h : R u (p ⟨x,hxD⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨x,hxD⟩,mem_iUnion.mpr ⟨h,hx ⟨x,hxD⟩⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨x,hxD⟩,mem_iUnion.mpr ⟨h,hx ⟨x,hxD⟩⟩⟩)
  have huA : u ∈ A := mem_iUnion.mpr ⟨⟨u,hu⟩, mem_iUnion.mpr
    ⟨hrel ⟨u,hu⟩ u (hx ⟨u,hu⟩) hug (p ⟨u,hu⟩) (hpV ⟨u,hu⟩) (hpG ⟨u,hu⟩), hx ⟨u,hu⟩⟩⟩
  have hvA := hD.subset_left_of_subset_union hA hB hab hcover ⟨u,hu,huA⟩ hv
  obtain ⟨x,hvx⟩ := mem_iUnion.mp hvA
  obtain ⟨hrx,hvx⟩ := mem_iUnion.mp hvx
  exact htrans hrx (hrel x (p x) (hpV x) (hpG x) v hvx hvg)

theorem open_contains_closed_parameterBox {n : ℕ} (D : Set (Fin n → ℝ))
    (hD : IsOpen D) (x : Fin n → ℝ) (hx : x ∈ D) :
    ∃ lo hi : Fin n → ℝ, InParameterBox lo hi x ∧ Icc lo hi ⊆ D := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hD x hx
  refine ⟨fun i => x i - ε/2, fun i => x i + ε/2, ?_, ?_⟩
  · intro i
    constructor <;> linarith
  · intro y hy
    apply hball
    apply lt_of_le_of_lt ?_ (half_lt_self hε)
    apply (dist_pi_le_iff (half_pos hε).le).mpr
    intro i
    rw [Real.dist_eq, abs_le]
    have hl := hy.1 i
    have hu := hy.2 i
    constructor <;> linarith

end
end KnotRemanence
