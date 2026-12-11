import TrexagonCompat
import RegularCylinderIsolation

namespace Trefoil.Cone
open Set Metric
open scoped Topology
noncomputable section

theorem finite_isolated_graph_boxes_at_levels {ι : Type*} [Fintype ι]
    {K : AnalyticKnot} {a b η ε : ℝ} (p t x : ι → ℝ)
    (distinct : Function.Injective t)
    (G : ∀ j, LateralHit K (t j) (x j) (p j))
    (hx : ∀ j, x j∈Ioo (0:ℝ) 1)
    (order : ∀ j, a < t j ∧ t j < b) (span : b < a+1)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ (B : ∀ j, LateralGraphBox K (t j)) (ρ : ι → ℝ) (hp : ∀ j, 0 < ρ j),
      (∀ j, t j-η < (B j).l ∧ (B j).r < t j+η) ∧
      (∀ j, (B j).closedCylinder (ρ j)⊆ball (K.curve (t j)) ε) ∧
      (∀ j k, j≠k → Disjoint ((B j).closedCylinder (ρ j)) ((B k).closedCylinder (ρ k))) ∧
      (∀ j z, ‖(B j).sourceGraph z‖ < ρ j) ∧
      (∀ j s, s∈Icc a b → s∉Ioo (B j).l (B j).r →
        K.curve s∈RegularResolution.cylinderExterior ((B j).scaledChart (ρ j) (hp j)).symm) := by
  classical
  have inj : Function.Injective (fun j => K.curve (t j)) := by
    intro j k eq
    apply distinct
    rcases lt_trichotomy (t j) (t k) with lt|same|lt
    · exact (OneHole.Extraction.curve_distinct_short K lt
        (by linarith [(order j).1,(order k).2])) eq.symm |>.elim
    · exact same
    · exact (OneHole.Extraction.curve_distinct_short K lt
        (by linarith [(order k).1,(order j).2])) eq |>.elim
  obtain ⟨U,openU,apart⟩ := (finite_range (fun j => K.curve (t j))).t2_separation
  have select (j : ι) :
      ∃ (B : LateralGraphBox K (t j)) (ρ : ℝ) (hp : 0 < ρ),
        t j-η < B.l ∧ B.r < t j+η ∧
        B.closedCylinder ρ⊆U (K.curve (t j))∩ball (K.curve (t j)) ε ∧
        (∀ z, ‖B.sourceGraph z‖ < ρ) ∧
        (∀ s∈Icc a b, s∉Ioo B.l B.r →
          K.curve s∈RegularResolution.cylinderExterior (B.scaledChart ρ hp).symm) :=
    (G j).isolated_graph_box (hx j) ⟨(order j).1,(order j).2,span⟩ hη
      ((openU _).2.inter isOpen_ball) ⟨(openU _).1,mem_ball_self hε⟩
  choose B ρ hp chosen using select
  refine ⟨B,ρ,hp,fun j => ⟨(chosen j).1,(chosen j).2.1⟩,
    fun j v hv => ((chosen j).2.2.1 hv).2,?_,
    fun j => (chosen j).2.2.2.1,fun j => (chosen j).2.2.2.2⟩
  intro j k ne
  exact (apart (mem_range_self j) (mem_range_self k) (fun eq => ne (inj eq))).mono
    (fun v hv => ((chosen j).2.2.1 hv).1) (fun v hv => ((chosen k).2.2.1 hv).1)

theorem finite_isolated_graph_boxes {ι : Type*} [Fintype ι]
    {K : AnalyticKnot} {a b p η ε : ℝ} (t x : ι → ℝ)
    (distinct : Function.Injective t)
    (G : ∀ j, LateralHit K (t j) (x j) p)
    (hx : ∀ j, x j∈Ioo (0:ℝ) 1)
    (order : ∀ j, a < t j ∧ t j < b) (span : b < a+1)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ (B : ∀ j, LateralGraphBox K (t j)) (ρ : ι → ℝ) (hp : ∀ j, 0 < ρ j),
      (∀ j, t j-η < (B j).l ∧ (B j).r < t j+η) ∧
      (∀ j, (B j).closedCylinder (ρ j)⊆ball (K.curve (t j)) ε) ∧
      (∀ j k, j≠k → Disjoint ((B j).closedCylinder (ρ j)) ((B k).closedCylinder (ρ k))) ∧
      (∀ j z, ‖(B j).sourceGraph z‖ < ρ j) ∧
      (∀ j s, s∈Icc a b → s∉Ioo (B j).l (B j).r →
        K.curve s∈RegularResolution.cylinderExterior ((B j).scaledChart (ρ j) (hp j)).symm) :=
  finite_isolated_graph_boxes_at_levels (fun _ => p) t x distinct G hx order span hη hε

end
end Trefoil.Cone
