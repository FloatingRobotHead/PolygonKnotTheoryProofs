import TrexagonCompat
import TransverseRibbonSection

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem narrow_ribbon_sphere_section_of_affine_return
    (B : ℝ × ℝ → Space) (smooth : ContDiff ℝ 1 B)
    (G : Space ≃ₜ Space) {A E : Space} (distinct : A≠E)
    {R c δ s₀ α β : ℝ}
    (radiusPositive : 0<R) (normalNonzero : c≠0) (patchPositive : 0<δ)
    (interior : s₀∈Ioo (0:ℝ) 1) (speed : β≠0)
    (inside : ∀ s∈Icc (0:ℝ) 1, α+β*s∈Icc (0:ℝ) 1)
    (rail : ∀ s∈Icc (0:ℝ) 1, B (s,1)=edge A E (α+β*s))
    (single : (G ⁻¹' sphere (0:Space) R) ∩ (edge A E '' Icc (0:ℝ) 1)=
      {edge A E (α+β*s₀)})
    (round : ∀ y∈ball (edge A E (α+β*s₀)) δ,
      G y=y-edge A E (α+β*s₀)+c • (E-A)) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          G (B (s,u.val))∈sphere (0:Space) R ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ := by
  let V := β • (E-A)
  have nz : V≠0 := smul_ne_zero speed (sub_ne_zero.mpr distinct.symm)
  have tangent : HasDerivAt (fun s => B (s,1)) V s₀ := by
    have derivative : HasDerivAt (fun s : ℝ => A+(α+β*s) • (E-A)) V s₀ := by
      simpa only [V,mul_one] using!
        (((hasDerivAt_id s₀).const_mul β).const_add α).smul_const (E-A) |>.const_add A
    apply derivative.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds interior.1 interior.2] with s hs
    rw [rail s (Ioo_subset_Icc_self hs)]
    unfold edge
    module
  have only : ∀ s∈Icc (0:ℝ) 1,
      G (B (s,1))∈sphere (0:Space) R ↔ s=s₀ := by
    intro s hs
    rw [rail s hs]
    constructor
    · intro hit
      have member : edge A E (α+β*s)∈
          (G ⁻¹' sphere (0:Space) R) ∩ (edge A E '' Icc (0:ℝ) 1) :=
        ⟨hit,α+β*s,inside s hs,rfl⟩
      rw [single,mem_singleton_iff] at member
      have params := chord_parameter_injective distinct member
      exact mul_left_cancel₀ speed (add_left_cancel params)
    · intro eq
      rw [eq]
      have member : edge A E (α+β*s₀)∈
          (G ⁻¹' sphere (0:Space) R) ∩ (edge A E '' Icc (0:ℝ) 1) := by
        rw [single]
        exact mem_singleton _
      exact member.1
  apply narrow_ribbon_sphere_section_of_nonzero_tangent B smooth G radiusPositive
    (div_ne_zero normalNonzero speed) patchPositive interior nz tangent only
  intro y hy
  have marked := rail s₀ (Ioo_subset_Icc_self interior)
  rw [marked] at hy ⊢
  rw [round y hy]
  congr 1
  dsimp [V]
  rw [smul_smul,div_mul_cancel₀ c speed]

structure SpanningSphereSection (B : Time × Time → Space) (G : Space ≃ₜ Space) (R : ℝ) where
  root : Time → Ioo (0:ℝ) 1
  continuous_root : Continuous root
  exact_section : ∀ s u : Time, G (B (s,u))∈sphere (0:Space) R ↔ s.val=(root u).val

namespace SpanningSphereSection
variable {B : Time × Time → Space} {G : Space ≃ₜ Space} {R : ℝ}

noncomputable def arc (sec : SpanningSphereSection B G R) (u : Time) : Space :=
  B (⟨sec.root u,Ioo_subset_Icc_self (sec.root u).property⟩,u)

theorem arc_continuous (sec : SpanningSphereSection B G R) (continuousB : Continuous B) :
    Continuous sec.arc := by
  apply continuousB.comp
  exact ((continuous_subtype_val.comp sec.continuous_root).subtype_mk _).prodMk continuous_id

theorem arc_isEmbedding (sec : SpanningSphereSection B G R)
    (embedded : Topology.IsEmbedding B) : Topology.IsEmbedding sec.arc := by
  apply (sec.arc_continuous embedded.continuous).isClosedEmbedding _ |>.isEmbedding
  intro u v eq
  exact congrArg Prod.snd (embedded.injective eq)

theorem intersection_eq_arc (sec : SpanningSphereSection B G R) :
    (G ⁻¹' sphere (0:Space) R) ∩ range B = range sec.arc := by
  ext x
  constructor
  · rintro ⟨hit,⟨s,u⟩,rfl⟩
    have eq := (sec.exact_section s u).mp hit
    have same : (⟨sec.root u,Ioo_subset_Icc_self (sec.root u).property⟩ : Time)=s :=
      Subtype.ext eq.symm
    exact ⟨u,by unfold arc; rw [same]⟩
  · rintro ⟨u,rfl⟩
    refine ⟨?_,mem_range_self _⟩
    exact (sec.exact_section _ u).mpr rfl

theorem short_edges_avoid (sec : SpanningSphereSection B G R) (u : Time) :
    G (B (0,u))∉sphere (0:Space) R ∧ G (B (1,u))∉sphere (0:Space) R := by
  constructor
  · intro hit
    have eq := (sec.exact_section 0 u).mp hit
    exact (sec.root u).property.1.ne' eq.symm
  · intro hit
    have eq := (sec.exact_section 1 u).mp hit
    exact (sec.root u).property.2.ne eq.symm

theorem arc_endpoints (sec : SpanningSphereSection B G R) :
    sec.arc 0∈range (fun s : Time => B (s,0)) ∧
    sec.arc 1∈range (fun s : Time => B (s,1)) :=
  ⟨mem_range_self _,mem_range_self _⟩
end SpanningSphereSection

theorem spanningSphereSection_of_strip
    (B : ℝ × ℝ → Space) (G : Space ≃ₜ Space) {R ε : ℝ}
    (hε : ε∈Ioo (0:ℝ) 1)
    (root : Icc (1-ε) 1 → Ioo (0:ℝ) 1) (continuousRoot : Continuous root)
    (exactRoot : ∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
      G (B (s,u.val))∈sphere (0:Space) R ↔ s=(root u).val) :
    Nonempty (SpanningSphereSection
      (fun p : Time × Time => B (p.1.val,1-ε+ε*p.2.val)) G R) := by
  let width (u : Time) : Icc (1-ε) 1 := ⟨1-ε+ε*u.val,
    le_add_of_nonneg_right (mul_nonneg hε.1.le u.property.1),
    by nlinarith [mul_le_mul_of_nonneg_left u.property.2 hε.1.le]⟩
  have continuousWidth : Continuous width := by
    apply Continuous.subtype_mk
    fun_prop
  exact ⟨⟨root ∘ width,continuousRoot.comp continuousWidth,
    fun s u => exactRoot (width u) s.val s.property⟩⟩

end
end Trefoil.Tangle
