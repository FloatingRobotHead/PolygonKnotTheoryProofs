import TrexagonCompat
import Trefoil.B07LongitudeReplacement

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

private theorem extended_cont {X : Type*} [MetricSpace X] {U : Set X} [DecidablePred (·∈U)]
    (op : IsOpen U) (h : U ≃ₜ U)
    (bound : ∀ (x : U) (q : X), q∉U → dist (h x).val q≤2*dist x.val q) :
    Continuous (Equiv.Perm.extendDomain h.toEquiv (Equiv.refl U) : X → X) := by
  let G := Equiv.Perm.extendDomain h.toEquiv (Equiv.refl U)
  have acts (x : U) : G x.val=(h x).val :=
    Equiv.Perm.extendDomain_apply_subtype h.toEquiv (Equiv.refl U) x.property
  have outside (q : X) (hq : q∉U) : G q=q :=
    Equiv.Perm.extendDomain_apply_not_subtype h.toEquiv (Equiv.refl U) hq
  have onU : ContinuousOn (G : X → X) U := by
    rw [continuousOn_iff_continuous_restrict]
    exact (show U.domRestrict (G : X → X)=fun x => (h x).val from funext acts) ▸
      (continuous_subtype_val.comp h.continuous)
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q∈U
  · exact (onU q hq).continuousAt (op.mem_nhds hq)
  · change ContinuousAt (G : X → X) q
    rw [Metric.continuousAt_iff]
    intro ε pos
    refine ⟨ε/2,by linarith,fun {x} small => ?_⟩
    rw [outside q hq]
    by_cases hx : x∈U
    · have eq := acts (⟨x,hx⟩ : U)
      rw [eq]
      exact (bound ⟨x,hx⟩ q hq).trans_lt (by change 2*dist x q<ε; linarith)
    · rw [outside x hx]; linarith

theorem extend_small_open_homeomorphism {X : Type*} [MetricSpace X] {U : Set X}
    (op : IsOpen U) (h : U ≃ₜ U)
    (small : ∀ (x : U) (q : X), q∉U → dist (h x).val x.val≤dist x.val q/2) :
    ∃ H : X ≃ₜ X, (∀ x : U, H x.val=(h x).val) ∧ ∀ q∉U, H q=q := by
  classical
  let E := Equiv.Perm.extendDomain h.toEquiv (Equiv.refl U)
  have fwd (x : U) (q : X) (hq : q∉U) : dist (h x).val q≤2*dist x.val q := by
    linarith [dist_triangle (h x).val x.val q,small x q hq,dist_nonneg (x:=x.val) (y:=q)]
  have back (y : U) (q : X) (hq : q∉U) : dist (h.symm y).val q≤2*dist y.val q := by
    have move := small (h.symm y) q hq
    rw [h.apply_symm_apply,dist_comm] at move
    linarith [dist_triangle (h.symm y).val y.val q]
  let H : X ≃ₜ X := { E with
    continuous_toFun := extended_cont op h fwd
    continuous_invFun := extended_cont op h.symm back }
  exact ⟨H,fun x => Equiv.Perm.extendDomain_apply_subtype h.toEquiv (Equiv.refl U) x.property,
    fun _ hq => Equiv.Perm.extendDomain_apply_not_subtype h.toEquiv (Equiv.refl U) hq⟩

theorem finite_longitude_of_local_straightening {P : TubeChart} (ep : IsOpenEmbedding P)
    (fill : ExteriorFilling P) {U : Set Space} (op : IsOpen U) (h : U ≃ₜ U)
    (small : ∀ (x : U) (q : Space), q∉U → dist (h x).val x.val≤dist x.val q/2)
    {a : ℝ} (half : 1/2≤a) (lt : a<1) (patch : AffineAnnulusPieces Space a)
    (marks : ∀ i (z : Disk) (r : Time) (w : Angle),
      z.val∈patch.piece i → squareToRound z=diskRay (r,w) →
      ∃ mem : track P (6-4*r.val) w∈U,
        patch.formula i z.val=(h ⟨track P (6-4*r.val) w,mem⟩).val) :
    ∃ d : ProperLongitudeFilling P, ∃ n, CoincidenceCover d.map n := by
  obtain ⟨H,acts,_⟩ := extend_small_open_homeomorphism op h small
  apply finite_disk_of_polygonal_collar ep fill
  refine ⟨H,squareToRound,squareToRound_norm,a,half,lt,patch,?_⟩
  intro i z r w hz eq
  obtain ⟨mem,atMark⟩ := marks i z r w hz eq
  exact atMark.trans (acts ⟨_,mem⟩).symm

end
end TrexagonTransfer.BandAnnulus
