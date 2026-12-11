import TrexagonCompat
import Trefoil.IsolatedBandSphere

namespace Trefoil.Tangle
open Set Metric Filter Topology
open scoped Topology
noncomputable section
open private strand_in_disk from CrossingBands

theorem surgery_on_fixed_exterior (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {k : ℝ} (small : |k|<1/4) :
    bandSmoothing (D ∘ chordBand k) (railClosure D O k) =
      D '' O ∪ (D ∘ chordBand 0) '' {p | p.1=0 ∨ p.1=1} := by
  let ends : Set (Time × Time) := {p | p.1=0 ∨ p.1=1}
  have face_eq {z u : Time} (h : z=0 ∨ z=1) : chordBand k (z,u)=chordBand 0 (z,u) := by
    rcases h with rfl|rfl
    · exact (chordBand_short_edges k 0 u).1
    · exact (chordBand_short_edges k 0 u).2
  have faces : (D ∘ chordBand k) '' ends=(D ∘ chordBand 0) '' ends :=
    image_congr (fun ⟨_,_⟩ h => congrArg D (face_eq h))
  change (railClosure D O k \ range (D ∘ chordBand k)) ∪ (D ∘ chordBand k) '' ends = _
  rw [show (D ∘ chordBand 0) '' {p | p.1=0 ∨ p.1=1}=(D ∘ chordBand k) '' ends from faces.symm]
  ext x
  constructor
  · rintro (⟨outer|rails,off⟩|face)
    · exact .inl outer
    · obtain ⟨e,z,rfl⟩ := mem_iUnion.mp rails
      exact (off ⟨(z,if e then 1 else 0),rfl⟩).elim
    · exact .inr face
  · rintro (⟨p,member,rfl⟩|face)
    · by_cases inBand : D p∈range (D ∘ chordBand k)
      · obtain ⟨⟨z,u⟩,eq⟩ := inBand
        have coords : p=chordBand k (z,u) := (D.injective eq).symm
        have sides := outside p member
        rw [coords] at sides
        right
        refine ⟨(z,u),?_,eq⟩
        rcases sides with low|high|far
        · exact .inl (Subtype.ext (le_antisymm low z.property.1))
        · exact .inr (Subtype.ext (le_antisymm z.property.2 high))
        · change 1≤‖(u.val:ℂ)*crossingStrand k z‖ at far
          rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1] at far
          exact (not_le_of_gt ((mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans_lt (strand_in_disk small z)) far).elim
      · exact .inl ⟨.inl ⟨p,member,rfl⟩,inBand⟩
    · exact .inr face

theorem MarkedCrossingChart.common_oriented_surgery {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ j : ℝ, |j|<1/4 →
      let D := C.box s
      let O := cylinderExterior D (E.D.family s)
      let B := D ∘ chordBand j
      bandSmoothing B (railClosure D O j) = range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) ∧
      (∀ e u, B (MarkedCrossingChart.face e,u)=C.endCap s (MarkedCrossingChart.face e) u) ∧
      ∀ e (p : Time × Time), B p∈range (C.smoothingCircle s e) ↔ p.1=MarkedCrossingChart.face e := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.original_exterior_near.filter_mono nhdsWithin_le_nhds,C.smoothingCircles_bandSurgery,
    small.filter_mono nhdsWithin_le_nhds,C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds] with s original surgery sk tr
  intro j sj
  dsimp only
  let D := C.box s
  let O := cylinderExterior D (E.D.family s)
  let B := D ∘ chordBand j
  have out : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖ := fun _ hp => hp.2
  have same := (surgery_on_fixed_exterior D O out sj).trans (surgery_on_fixed_exterior D O out sk).symm
  have physical := same.trans (original.2.1 ▸ surgery)
  have feet (e : Bool) (u : Time) : B (MarkedCrossingChart.face e,u)=C.endCap s (MarkedCrossingChart.face e) u := by
    cases e
    · exact congrArg D (chordBand_short_edges j _ u).2
    · exact congrArg D (chordBand_short_edges j _ u).1
  have on (e : Bool) (u : Time) : B (MarkedCrossingChart.face e,u)∈range (C.smoothingCircle s e) := by
    rw [(tr.1 e).2,feet]; exact .inr ⟨u,rfl⟩
  refine ⟨physical,feet,?_⟩
  intro e p
  constructor
  · intro h

    have inUnion : B p∈range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) := by
      cases e
      · exact .inl h
      · exact .inr h
    have member := (physical.ge inUnion)
    rcases member with ⟨_,off⟩|⟨q,hq,eq⟩
    · exact (off ⟨p,rfl⟩).elim
    · have sameZ : q.1=p.1 := Subtype.ext (congrArg Prod.fst (D.injective eq))
      have zface : p.1=0 ∨ p.1=1 := sameZ ▸ hq
      rcases p with ⟨z,u⟩
      change z=0 ∨ z=1 at zface
      cases e
      · exact zface.resolve_left (fun hz => Set.disjoint_left.mp tr.2 h (by subst z; exact on true u))
      · exact zface.resolve_right (fun hz => Set.disjoint_left.mp tr.2 (by subst z; exact on false u) h)
  · rintro eq
    exact (Prod.ext eq rfl : p=(MarkedCrossingChart.face e,p.2)) ▸ on e p.2

theorem MarkedCrossingChart.fixed_exterior_crossing_pair {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, let D := C.box s
      let O := cylinderExterior D (E.D.family s)
      ∀ e : Bool, let j : ℝ := if e then 1/8 else -(1/8)
        Topology.IsEmbedding (D ∘ chordBand j) ∧
        bandSmoothing (D ∘ chordBand j) (railClosure D O j) =
          range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) ∧
        (∀ side (p : Time × Time), D (chordBand j p)∈range (C.smoothingCircle s side) ↔ p.1=MarkedCrossingChart.face side) ∧
        ∀ t∈U, decide (E.b<t)=e → AmbientIsotopic (railClosure D O j) (E.D.family t) := by
  obtain ⟨U,hu,positive⟩ := C.resolution_on_original_exterior true fan
  obtain ⟨V,hv,negative⟩ := C.resolution_on_original_exterior false fan
  refine ⟨_,inter_mem hu (inter_mem hv (C.common_oriented_surgery.and C.local_tangle)),?_⟩
  rintro s ⟨su,sv,surgery,_⟩
  dsimp only
  intro e
  let j : ℝ := if e then 1/8 else -(1/8)
  have bounds : |j|<1/4 := by rw [abs_lt]; cases e <;> norm_num [j]
  have nz : j≠0 := by cases e <;> norm_num [j]
  have sign : decide (0<j)=e := by cases e <;> norm_num [j]
  obtain ⟨link,_,sides⟩ := surgery j bounds
  refine ⟨(C.box s).isEmbedding.comp (chordBand_isEmbedding nz),link,sides,?_⟩
  rintro t ⟨tu,tv,_,model⟩ ht
  have localModel := crossing_strand_model bounds nz
  rw [sign] at localModel
  rw [ht] at model
  cases e
  · exact negative s sv t tv _ localModel model
  · exact positive s su t tu _ localModel model

end
end Trefoil.Tangle
