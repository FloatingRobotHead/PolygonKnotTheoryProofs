import TrexagonCompat
import Trefoil.B07AnnulusDisks
import Trefoil.B07AttachedDisk

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

structure AnnulusTube (a : Cylinder → Space) where
  chart : TubeChart
  openEmb : IsOpenEmbedding chart
  trace : ∀ t : Time, ∀ w, track chart t.val w=a (t,w)

private noncomputable def flipPlane : (Plane × Angle) ≃ₜ (Plane × Angle) where
  toFun := fun p => ((1-p.1.1,p.1.2),p.2)
  invFun := fun p => ((1-p.1.1,p.1.2),p.2)
  left_inv := by rintro ⟨⟨x,y⟩,w⟩; simp
  right_inv := by rintro ⟨⟨x,y⟩,w⟩; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def orient (i : Bool) (t : Time) : Time := if i then unitInterval.symm t else t
private noncomputable def label (i e : Bool) := if i then !e else e

private theorem orient_face (i e : Bool) : orient i (face e)=face (label i e) := by
  cases i <;> cases e <;> simp [orient,face,label]

private theorem orient_twice (i : Bool) (t : Time) : orient i (orient i t)=t := by
  cases i <;> simp [orient]

private theorem label_twice (i e : Bool) : label i (label i e)=e := by
  cases i <;> cases e <;> rfl

private noncomputable def orientedChart {a : Cylinder → Space} (U : AnnulusTube a) (i : Bool) : TubeChart :=
  if i then U.chart ∘ flipPlane else U.chart

private theorem oriented_open {a : Cylinder → Space} (U : AnnulusTube a) (i : Bool) :
    IsOpenEmbedding (orientedChart U i) := by
  cases i
  · exact U.openEmb
  · exact U.openEmb.comp flipPlane.isOpenEmbedding

private theorem oriented_trace {a : Cylinder → Space} (U : AnnulusTube a) (i : Bool) (t : Time) (w : Angle) :
    track (orientedChart U i) t.val w=a (orient i t,w) := by
  cases i
  · exact U.trace t w
  · exact U.trace (unitInterval.symm t) w

structure SurgeryDisks {B : Square → Space} {L : Bool → Set Space} (a : MarkedAnnulus B L) where
  map : Bool → RoundDisk → Space
  emb : ∀ e, IsEmbedding (map e)
  disjoint : Disjoint (range (map false)) (range (map true))
  circles : ∀ e, range (map e ∘ boundaryPoint)=L e
  annulusContact : ∀ e (p : Cylinder), a.map p∈range (map e) ↔ p.1=face e
  bandContact : ∀ e (p : Square), B p∈range (map e) ↔ p.1=face e

theorem step_four (dehn : NeatDehnLemma) {B : Square → Space} {L : Bool → Set Space}
    (a : MarkedAnnulus B L) (U : AnnulusTube a.map) (inside : Bool)
    (split : SphereSeparated (L inside) (L (!inside))) : Nonempty (SurgeryDisks a) := by
  let P := orientedChart U inside
  have rim (e : Bool) : range (track P (face e).val)=L (label inside e) := by
    have eq : track P (face e).val=fun w => a.map (face (label inside e),w) := by
      funext w; rw [oriented_trace,orient_face]
    rw [eq,a.rims]
  have hi : range (track P 1)=L inside := by
    have h := rim false
    cases inside <;> exact h
  have ho : range (track P 0)=L (!inside) := by
    have h := rim true
    cases inside <;> exact h
  obtain ⟨D⟩ := disks_in_split_tube dehn P (oriented_open U inside) (hi ▸ ho ▸ split)
  let d (e : Bool) := D.map (label inside e)
  have tr (e : Bool) (p : Cylinder) : a.map p∈range (d e) ↔ p.1=face e := by
    rcases p with ⟨t,w⟩
    have eq : track P (orient inside t).val w=a.map (t,w) := by
      rw [oriented_trace,orient_twice]
    rw [←eq]
    change track P (orient inside t).val w∈range (D.map (label inside e)) ↔ t=face e
    rw [D.contact,←orient_face]
    exact ⟨fun h => (orient_twice inside t).symm.trans
      ((congrArg (orient inside) h).trans (orient_twice inside (face e))),congrArg (orient inside)⟩
  refine ⟨⟨d,fun e => D.emb _,?_,?_,tr,?_⟩⟩
  · cases inside
    · exact D.disjoint
    · exact D.disjoint.symm
  · intro e
    have eq : d e ∘ boundaryPoint=track P (face (label inside e)).val :=
      funext (D.boundary (label inside e))
    rw [eq,rim,label_twice]
  · intro e p
    rw [←a.band p]; exact tr e (p.1,halfAngle false p.2)

theorem step_four_for_standard (dehn : NeatDehnLemma) {S : Set Space} {B : Square → Space}
    {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S B A i)
    (a : MarkedAnnulus B (fun e => range (A e))) (U : AnnulusTube a.map) :
    Nonempty (SurgeryDisks a) := step_four dehn a U i std.split

theorem span_from_step_four (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    {a : MarkedAnnulus (J ∘ coord) (fun e => range (A e))} (D : SurgeryDisks a)
    (F : Space ≃ₜ (ℝ × ℂ)) (flat : F ⁻¹' bandFlatDisk=range (D.map i)) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧
      Nonempty (Span (J ∘ coord) V r) := by
  apply span_of_attached_disk J std
  have inc (e : Bool) : range (A e) ⊆ range (D.map e) := by
    rw [←D.circles e]; exact range_comp_subset_range _ _
  have apart : Disjoint (range (D.map i)) (range (D.map (!i))) := by
    cases i
    · exact D.disjoint
    · exact D.disjoint.symm
  refine ⟨F,fun x hx => (flat ▸ inc i hx : x∈F ⁻¹' bandFlatDisk),?_,?_⟩
  · intro x hx hit
    exact disjoint_left.mp apart (flat ▸ (hit : x∈F ⁻¹' bandFlatDisk)) (inc (!i) hx)
  · intro z hit
    apply (D.bandContact i (z,0)).mp
    rw [←flat]; exact hit

end
end TrexagonTransfer.BandAnnulus
