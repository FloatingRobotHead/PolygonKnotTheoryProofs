import TrexagonCompat
import RegularGraphTransport
import Trefoil.PhysicalTransition

namespace Trefoil.GraphMetric
open Set Filter Metric
open scoped Topology
noncomputable section

structure TwoArcFamily (W : Type*) [TopologicalSpace W] where
  arc : W → Bool → ℝ → Space
  slope : W → Bool → ℝ → Space
  values : ∀ b, Continuous (fun q : W × ℝ => arc q.1 b q.2)
  slopes : ∀ b, Continuous (fun q : W × ℝ => slope q.1 b q.2)
  derivative : ∀ w b s, HasStrictDerivAt (arc w b) (slope w b s) s
  joined : ∀ w (s : Time), s=0 ∨ s=1 → arc w false s=arc w true s

namespace TwoArcFamily
variable {W : Type*} [TopologicalSpace W] (F : TwoArcFamily W)

def trace (w : W) : Set Space := ⋃ b : Bool, range (fun s : Time => F.arc w b s)

def embeddedEdges (w : W) : Prop :=
  ∀ b : Bool, Function.Injective (fun s : Time => F.arc w b s)

def onlyJoins (w : W) : Prop :=
  ∀ s t : Time, F.arc w false s=F.arc w true t → s=t ∧ (s=0 ∨ s=1)

def regularEdges (w : W) : Prop :=
  (∀ b (s : Time), F.slope w b s ≠ 0) ∧ F.embeddedEdges w ∧
  ∀ s : Time, s=0 ∨ s=1 → LinearIndependent ℝ ![F.slope w false s,F.slope w true s]

theorem regularEdges_near {z : W} (base : F.regularEdges z) : ∀ᶠ w in 𝓝 z, F.regularEdges w := by
  have nz (b : Bool) : ∀ᶠ w in 𝓝 z, ∀ s : Time, F.slope w b s ≠ 0 := by
    have all := isCompact_univ (X:=Time) |>.eventually_forall_of_forall_eventually
      (x₀:=z) (P:=fun w (s : Time) => F.slope w b s ≠ 0) (fun s _ =>
        ((F.slopes b).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousAt.eventually_ne (base.1 b s))
    simpa using! all
  have embed (b : Bool) : ∀ᶠ w in 𝓝 z, Function.Injective (fun s : Time => F.arc w b s) := by
    let f (w : W) (_ : Unit) (s : ℝ) := F.arc w b s
    let d (w : W) (_ : Unit) (s : ℝ) := F.slope w b s
    have metric := edgeMetric_of_regular_linearlyIndependent (f z) (fun i s => d z i s)
      (fun _ s => F.derivative z b s) (fun _ s => base.1 b s) (fun _ => base.2.1 b)
      (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)
    have matched : ∀ᶠ w in 𝓝 z, ∀ i j (s t : Time), f z i s=f z j t → f w i s=f w j t :=
      .of_forall fun _ _ _ _ _ eq => congrArg _ (congrArg Subtype.val (base.2.1 b eq))
    filter_upwards [c1_graph_transport f d (fun _ => F.values b) (fun _ => F.slopes b)
      (fun w _ s => (F.derivative w b s).hasDerivAt) z metric matched] with w h
    obtain ⟨H,_,_,_,last⟩ := h
    intro s t eq
    exact base.2.1 b ((H 1).injective (((last () s).trans eq).trans (last () t).symm))
  have ends (s : Time) (hs : s=0 ∨ s=1) :
      ∀ᶠ w in 𝓝 z, LinearIndependent ℝ ![F.slope w false s,F.slope w true s] := by
    have cv (b : Bool) : Continuous (fun w => F.slope w b s) := (F.slopes b).comp (continuous_id.prodMk continuous_const)
    have cc : Continuous (fun w => ![F.slope w false s,F.slope w true s]) := by
      apply continuous_pi; intro i; fin_cases i <;> first | exact cv false | exact cv true
    exact cc.continuousAt.eventually (base.2.2 s hs).eventually
  filter_upwards [Filter.eventually_all.mpr nz,Filter.eventually_all.mpr embed,ends 0 (.inl rfl),
    ends 1 (.inr rfl)] with w reg emb left right
  exact ⟨reg,emb,fun s hs => hs.elim (fun eq => eq ▸ left) (fun eq => eq ▸ right)⟩

theorem local_motion {z : W} (good : F.regularEdges z) (only : F.onlyJoins z) :
    ∀ᶠ w in 𝓝 z, AmbientIsotopic (F.trace z) (F.trace w) := by
  have ind (i j : Bool) (ne : i≠j) (s t : Time) (eq : F.arc z i s=F.arc z j t) :
      LinearIndependent ℝ ![F.slope z i s,F.slope z j t] := by
    cases i <;> cases j
    · exact (ne rfl).elim
    · obtain ⟨rfl,hs⟩ := only s t eq; exact good.2.2 _ hs
    · obtain ⟨rfl,hs⟩ := only t s eq.symm
      exact (LinearIndependent.pair_symm_iff).mpr (good.2.2 _ hs)
    · exact (ne rfl).elim
  have matched : ∀ᶠ w in 𝓝 z, ∀ i j (s t : Time), F.arc z i s=F.arc z j t → F.arc w i s=F.arc w j t := by
    refine .of_forall ?_
    intro w i j s t eq
    by_cases same : i=j
    · subst j; exact congrArg _ (congrArg Subtype.val (good.2.1 i eq))
    cases i <;> cases j
    · exact (same rfl).elim
    · obtain ⟨rfl,hs⟩ := only s t eq; exact F.joined w _ hs
    · obtain ⟨rfl,hs⟩ := only t s eq.symm; exact (F.joined w _ hs).symm
    · exact (same rfl).elim
  filter_upwards [c1_graph_transport F.arc F.slope F.values F.slopes
    (fun w b s => (F.derivative w b s).hasDerivAt) z
    (edgeMetric_of_regular_linearlyIndependent (F.arc z) _ (fun b s => F.derivative z b s)
      good.1 good.2.1 ind) matched] with w motion
  obtain ⟨H,hc,ic,h0,last⟩ := motion
  refine ⟨H,hc,ic,h0,?_⟩
  unfold trace
  rw [image_iUnion]; apply iUnion_congr; intro b
  rw [←range_comp]
  exact congrArg range (funext (last b))

end TwoArcFamily
end
end Trefoil.GraphMetric
