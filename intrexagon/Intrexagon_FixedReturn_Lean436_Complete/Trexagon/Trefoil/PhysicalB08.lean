import TrexagonCompat
import Trefoil.SectionB08
import Trefoil.SplitBandEndpointLabels
import Trefoil.SectionCComplete

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Topology Tangle Tangle.BandTrim
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

theorem regularize_physical_sample (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {k : ℝ}
    (unknot : IsUnknot S) (nk : k≠0) (small : |k|<1/4)
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (W : Space ≃ₜ Space) (r : ℝ) (f g : CircleMap) (ef : IsEmbedding f) (eg : IsEmbedding g)
    (surgery : bandSmoothing (D ∘ chordBand k) S=range f∪range g)
    (ins : MapsTo W (range f) (ball 0 r)) (outs : MapsTo W (range g) (closedBall 0 r)ᶜ)
    (P : Span (D ∘ chordBand k) W r) :
    ∃ Q : PhysicalBandSphereData D k (bandSmoothing (D ∘ chordBand k) S),
      MapsTo Q.W (range f) (ball 0 Q.radius) ∧ MapsTo Q.W (range g) (closedBall 0 Q.radius)ᶜ := by
  let B := D ∘ chordBand k
  have base (z : Time) : B (z,0)=D (z.val,0) := by simp [B,chordBand]
  have corner : B (0,0)∈S := (base 0).symm ▸ (trace 0 0 (by simp)).mpr (.inl rfl)
  have inn {x : Space} (hx : x∈range f) : ‖W x‖<r := mem_ball_zero_iff.mp (ins hx)
  have out {x : Space} (hx : x∈range g) : r<‖W x‖ :=
    lt_of_not_ge (fun h => outs hx (mem_closedBall_zero_iff.mpr h))
  have disjoint : Disjoint (range f) (range g) :=
    disjoint_left.mpr (fun _ hf hg => (not_lt_of_ge (inn hf).le) (out hg))
  have ends := split_surgery_tip_labels (D.continuous.comp (chordBand_isEmbedding nk).continuous)
    (unknot_preconnected unknot) corner surgery (isCompact_range ef.continuous).isClosed
    (isCompact_range eg.continuous).isClosed disjoint (range_nonempty f) (range_nonempty g)
  have order : (‖W (D (0,0))‖<r ∧ r<‖W (D (1,0))‖) ∨ (r<‖W (D (0,0))‖ ∧ ‖W (D (1,0))‖<r) := by
    change (B (0,0)∈range f ∧ B (1,0)∈range g) ∨ (B (0,0)∈range g ∧ B (1,0)∈range f) at ends
    rw [base,base] at ends
    exact ends.imp (fun h => ⟨inn h.1,out h.2⟩) (fun h => ⟨out h.1,inn h.2⟩)
  let c := (P.arc 0).1
  have hits (z : ℝ) (hz : z∈Icc (0:ℝ) 1) : ‖W (D (z,0))‖=r ↔ z=c.val := by
    have hit := P.lower_hit ⟨z,hz⟩
    change W (B _)∈sphere 0 r ↔ _ at hit
    simpa only [base,mem_sphere_zero_iff_norm,Subtype.ext_iff,c] using! hit
  have no0 : ‖W (D (0,0))‖≠r := order.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have no1 : ‖W (D (1,0))‖≠r := order.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hc : c.val∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne c.property.1
    (fun h => no0 ((hits 0 ⟨le_rfl,zero_le_one⟩).mpr h)),lt_of_le_of_ne c.property.2
    (fun h => no1 ((hits 1 ⟨zero_le_one,le_rfl⟩).mpr h.symm))⟩
  obtain ⟨V,d,s,L,dp,hs,newIn,newOut,one,der,t⟩ := transverse_rail_of_topological_hit D W
    (isCompact_range eg.continuous) hc hits order (fun _ h => inn h) (fun _ h => out h)
  let O := cylinderExterior D S
  have recover : railClosure D O k=S := railClosure_of_cylinder_trace D S small trace
  have clear (x) (hx : x∈bandSmoothing B (railClosure D O k)) : ‖V x‖≠d := by
    rw [recover,surgery] at hx
    exact hx.elim (fun h => (newIn x h).ne) (fun h => (newOut x h).ne')
  have made := band_sphere_of_single_rail D O (fun _ h => h.2) nk small hs V dp
    clear (fun z => one z.val z.property) der t
  rw [recover] at made
  obtain ⟨Q,radius,fix,_⟩ := made
  let data : PhysicalBandSphereData D k (bandSmoothing B S) :=
    ⟨Q.chart,Q.radius,Q.pos,Q.misses,Q.spanning.arc,Q.spanning.embedding,Q.spanning.start,
      Q.spanning.finish,Q.spanning.interior,(physical_band_intersection_iff _ _).mpr Q.spanning.intersection,
      Q.derivative,Q.regular,Q.transverse⟩
  refine ⟨data,?_,?_⟩
  · intro x hx
    change Q.chart x∈ball 0 Q.radius
    rw [fix (surgery ▸ Or.inl hx),radius]
    exact mem_ball_zero_iff.mpr (newIn x hx)
  · intro x hx
    change Q.chart x∈(closedBall 0 Q.radius)ᶜ
    rw [fix (surgery ▸ Or.inr hx),radius]
    exact fun h => (not_le_of_gt (newOut x hx)) (mem_closedBall_zero_iff.mp h)

noncomputable def SplitResolutionTopologicalSpans : Prop :=
  ∀ (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (k : ℝ),
    IsCompact S → IsUnknot S → k≠0 → |k|<1/4 →
    (∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z)) →
    (∃ W : Space ≃ₜ Space, ∃ r>0, SeparatedSmoothing W r (bandSmoothing (D ∘ chordBand k) S)) →
    ∃ (W : Space ≃ₜ Space) (r : ℝ), SeparatedSmoothing W r (bandSmoothing (D ∘ chordBand k) S) ∧
      Nonempty (Span (D ∘ chordBand k) W r)

theorem split_resolution_spanning_spheres_of_topological_spans (topological : SplitResolutionTopologicalSpans) :
    SplitResolutionSpanningSpheres := by
  intro D S k cs unk nk small trace split
  obtain ⟨W,r,⟨f,g,ef,eg,surgery,ins,out⟩,⟨P⟩⟩ := topological D S k cs unk nk small trace split
  obtain ⟨Q,_,_⟩ := regularize_physical_sample D unk nk small trace W r f g ef eg surgery ins out P
  exact ⟨Q⟩

theorem manuscript_of_topological_resolution_spans (b07 : SplitResolutionTopologicalSpans) :
    Manuscript.ManuscriptClaim :=
  manuscript_of_split_resolution_spanning_spheres (split_resolution_spanning_spheres_of_topological_spans b07)

end
end Trefoil.OneHole.Extraction.ProofBlocks
