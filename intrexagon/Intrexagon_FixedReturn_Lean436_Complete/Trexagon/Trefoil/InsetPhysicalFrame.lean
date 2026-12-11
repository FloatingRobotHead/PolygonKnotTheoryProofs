import TrexagonCompat
import Trefoil.InsetClosedCircles

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section
namespace BandTrim
open MarkedCrossingChart
abbrev CircleMap := AddCircle (3:ℝ) → Space

structure Frame (S : Set Space) (B : Time × Time → Space) (A : Bool → CircleMap)
    (X : Bool → Time → Space) : Prop where
  band_emb : IsEmbedding B
  arc_emb : ∀ e, IsEmbedding (X e)
  start : ∀ e, X e 0=B (face e,1)
  finish : ∀ e, X e 1=B (face e,0)
  trace : ∀ p, B p∈S ↔ p.2=0 ∨ p.2=1
  incidence : ∀ e p, B p∈range (X e) ↔ p.1=face e ∧ (p.2=0 ∨ p.2=1)
  exterior : ∀ e, range (X e)⊆S
  outside : ∀ x∈S, x∉range B → ∃ e, x∈range (X e)
  components : ∀ e, range (A e)=range (X e) ∪ range (fun u : Time => B (face e,u))

end BandTrim

namespace MarkedCrossingChart
open BandTrim
variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

theorem prescribed_band_frame :
    ∀ᶠ s in 𝓝[≠] E.b, Frame (E.D.family s) (C.box s ∘ chordBand (C.height s))
      (C.smoothingCircle s) (C.exteriorArc s) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.standard_band_away_from_corners,C.exterior_arcs_of_surgery,
    C.common_oriented_surgery,C.smoothingCircles_bandSurgery,small.filter_mono nhdsWithin_le_nhds]
    with s setup arcs common surgery sk
  obtain ⟨hk,V,_,rect,except,rails⟩ := setup
  let B := C.box s ∘ chordBand (C.height s)
  have feet (e : Bool) (u : Time) : B (face e,u)=C.endCap s (face e) u := (common _ sk).2.1 e u
  have start (e : Bool) : C.exteriorArc s e 0=B (face e,1) := (arcs.1 e).2.1.trans (feet e 1).symm
  have finish (e : Bool) : C.exteriorArc s e 1=B (face e,0) := (arcs.1 e).2.2.1.trans (feet e 0).symm
  have outer (e : Bool) : range (C.exteriorArc s e)⊆E.D.family s := fun _ h => ((arcs.1 e).2.2.2.1.le h).1
  have tr (p : Time × Time) : B p∈E.D.family s ↔ p.2=0 ∨ p.2=1 := by
    by_cases hv : coord p∈V
    · change (C.box s ∘ chordBand (C.height s)) p∈_ ↔ _
      rw [←rect p]
      apply (rails (coord p) hv).trans
      change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
      constructor
      · exact fun h => h.imp (fun h => Subtype.ext (Complex.ofReal_injective h)) (fun h => Subtype.ext (Complex.ofReal_injective h))
      · rintro (h|h) <;> rw [h] <;> simp
    · have hn := mt (except p).2 hv
      have hz : p.1=0 ∨ p.1=1 := by tauto
      have hu : p.2=0 ∨ p.2=1 := by tauto
      have old : ∃ e : Bool, p.1=face e := by rcases hz with l|r; exact ⟨true,l⟩; exact ⟨false,r⟩
      obtain ⟨e,he⟩ := old
      refine iff_of_true (outer e ?_) hu
      rcases hu with l|r
      · exact ⟨1,(finish e).trans (congrArg B (Prod.ext he.symm l.symm))⟩
      · exact ⟨0,(start e).trans (congrArg B (Prod.ext he.symm r.symm))⟩
  refine ⟨(C.box s).isEmbedding.comp (chordBand_isEmbedding hk),fun e => (arcs.1 e).1,start,finish,tr,?_,outer,?_,?_⟩
  · intro e p
    rw [(arcs.1 e).2.2.2.1,mem_inter_iff,tr,(common _ sk).2.2]
    exact and_comm
  · intro x hx off
    have mem : x∈range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) :=
      surgery ▸ (Or.inl ⟨hx,off⟩ : x∈bandSmoothing B (E.D.family s))
    rcases mem with l|r
    · exact ⟨false,(arcs.1 false).2.2.2.1.ge ⟨hx,l⟩⟩
    · exact ⟨true,(arcs.1 true).2.2.2.1.ge ⟨hx,r⟩⟩
  · intro e
    rw [(arcs.1 e).2.2.2.2]
    have h : (fun u : Time => B (face e,u))=C.endCap s (face e) := funext (feet e)
    rw [h]

end MarkedCrossingChart
end
end Trefoil.Tangle
