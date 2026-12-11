import TrexagonCompat
import PolygonalGerms

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Filter Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

noncomputable def OneArcSphere (a : Bool → CircleMap) (b : Time × Time → Space) (i : Bool) : Prop :=
  ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (r : ℝ), 0 < r ∧
    MapsTo H (finitePoint pole '' range (a i)) (finitePoint pole '' ball 0 r) ∧
    MapsTo H (finitePoint pole '' range (a (!i))) (finitePoint pole '' closedBall 0 r)ᶜ ∧
    ProperArcIntersection (finitePoint pole ∘ b) (H ⁻¹' (finitePoint pole '' sphere 0 r))

noncomputable def PolyhedralBandSphere : Prop :=
  ∀ (a : Bool → CircleMap) (b : Time × Time → Space) (i : Bool),
    (∀ e, IsEmbedding (a e)) → Disjoint (range (a false)) (range (a true)) →
    IsEmbedding b → (∀ e p, b p ∈ range (a e) ↔ p.1 = face e) →
    (∀ m, Polyhedral (marked (bandSum b a) b a m)) →
    SphereSeparated (range (a i)) (range (a (!i))) →
    (∃ H : Space ≃ₜ Space, H '' bandSum b a = roundCircle) → OneArcSphere a b i

private theorem pull_arc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) (b : Time × Time → X) (D : Set Y)
    (h : ProperArcIntersection (F ∘ b) D) :
    ProperArcIntersection b (F ⁻¹' D) := by
  obtain ⟨c, emb, hit, clear⟩ := h
  let d : C(Time,X) := ⟨F.symm ∘ c,F.symm.continuous.comp c.continuous⟩
  refine ⟨d,F.symm.isEmbedding.comp emb,?_,?_⟩
  · ext x
    change (∃ t, F.symm (c t) = x) ↔ _
    constructor
    · rintro ⟨t,ht⟩
      have eq := F.symm_apply_eq.mp ht
      have hc : F x ∈ range c := ⟨t,eq⟩
      rw [hit] at hc
      obtain ⟨u,hu⟩ := hc.2
      exact ⟨hc.1,⟨u,F.injective hu⟩⟩
    · rintro ⟨hx,⟨p,rfl⟩⟩
      have hc : F (b p) ∈ range c := hit.symm ▸ ⟨hx,⟨p,rfl⟩⟩
      obtain ⟨t,ht⟩ := hc
      exact ⟨t,F.symm_apply_eq.mpr ht⟩
  · rintro t h0 h1 ⟨p,hp,eq⟩
    apply clear t h0 h1
    exact ⟨p,hp,(F.symm_apply_eq.mp eq.symm).symm⟩

theorem pull_one_arc_sphere (G : Space ≃ₜ Space) (a : Bool → CircleMap)
    (b : Time × Time → Space) (i : Bool)
    (h : OneArcSphere (fun e => G ∘ a e) (G ∘ b) i) : OneArcSphere a b i := by
  let Q := compactificationToSphere pole
  let T := (Q.symm.trans G.onePointCongr).trans Q
  have acts (x : Space) : T (finitePoint pole x) = finitePoint pole (G x) := by
    simp [T,Q,finitePoint]
  obtain ⟨H,r,pos,left,right,arc⟩ := h
  refine ⟨T.trans H,r,pos,?_,?_,?_⟩
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change H (T (finitePoint pole (a i t))) ∈ _
    rw [acts]
    exact left ⟨_,⟨t,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change H (T (finitePoint pole (a (!i) t))) ∈ _
    rw [acts]
    exact right ⟨_,⟨t,rfl⟩,rfl⟩
  · have eq : T ∘ (finitePoint pole ∘ b) = finitePoint pole ∘ (G ∘ b) := funext fun p => acts (b p)
    rw [← eq] at arc
    exact pull_arc T (finitePoint pole ∘ b) _ arc

theorem span_of_polyhedral_sphere (bandTheorem : PolyhedralBandSphere)
    (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {a : Bool → CircleMap} {i : Bool}
    (s : StandardBandSum S (J ∘ coord) a i) (model : GloballyPolyhedral (marked S (J ∘ coord) a)) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), (∀ e, range (a e) ⊆ side W r i e) ∧
      Nonempty (Span (J ∘ coord) W r) := by
  obtain ⟨G,poly⟩ := model
  let b := J ∘ coord
  let A (e : Bool) := G ∘ a e
  let B := G ∘ b
  have sum : bandSum B A = G '' S := by
    calc bandSum B A = G '' bandSum b a := by
           simp only [bandSum_edges,A,B,range_comp,image_union,image_diff G.injective,image_comp]
         _ = G '' S := congrArg _ s.inverse_surgery
  have marks (m) : Polyhedral (marked (bandSum B A) B A m) := by
    cases m with
    | band => change Polyhedral (range (G ∘ b)); rw [range_comp]; exact poly .band
    | sum => exact sum.symm ▸ poly .sum
    | component e => change Polyhedral (range (G ∘ a e)); rw [range_comp]; exact poly (.component e)
  obtain ⟨W,r,rp,lin,lout⟩ := s.split
  have split : SphereSeparated (range (A i)) (range (A (!i))) := by
    refine ⟨G.symm.trans W,r,rp,?_,?_⟩ <;> rintro _ ⟨t,rfl⟩
    · simpa [A] using! lin (mem_range_self t)
    · simpa [A] using! lout (mem_range_self t)
  obtain ⟨U,_,_,_,round⟩ := s.unknot
  change (U 1) '' S = roundCircle at round
  have unk : (G.symm.trans (U 1)) '' bandSum B A = roundCircle := by
    rw [sum,image_image]
    simpa using! round
  have onBand := bandTheorem A B i (fun e => G.isEmbedding.comp (s.circles_embedded e))
    (by simpa [A,range_comp] using! disjoint_image_of_injective G.injective s.circles_disjoint)
    (G.isEmbedding.comp s.band_embedded)
    (fun e p => by simpa [A,B,range_comp,b] using! s.short_sides e p) marks split ⟨_,unk⟩
  obtain ⟨H,q,positive,ins,out,arc⟩ := pull_one_arc_sphere G a b i onBand
  rw [←range_comp] at ins out
  obtain ⟨Y,labels,span,_⟩ := span_from_unpointed_sphere pole J s H positive ins out arc
  exact ⟨Y,q,labels,span⟩

end
end TrexagonTransfer.PlanarBand.Direct
