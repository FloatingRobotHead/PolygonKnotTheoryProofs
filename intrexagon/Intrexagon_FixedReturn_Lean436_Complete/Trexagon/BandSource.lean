import TrexagonCompat
import SphereCoordinates
import IntervalSource

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

noncomputable def LocallyFlatSurface (D : Set AmbientThreeSphere) : Prop :=
  ∀ x ∈ D, ∃ U : Set AmbientThreeSphere, IsOpen U ∧ x ∈ U ∧
    ∃ F : U ≃ₜ Space, ∀ u : U, u.val ∈ D ↔ (F u) 2 = 0

noncomputable def Schoenflies : Prop :=
  ∀ D : Set AmbientThreeSphere, Nonempty (equator ≃ₜ D) → LocallyFlatSurface D →
    ∃ H : AmbientThreeSphere ≃ₜ AmbientThreeSphere, H '' equator = D

noncomputable def SingleProperArc {X : Type*} (B : Time × Time → X) (D : Set X) : Prop :=
  ∃ c : Time → Time × Time, IsEmbedding c ∧ range c = B ⁻¹' D ∧
    ∀ t, (0 < (c t).1 ∧ (c t).1 < 1 ∧ 0 < (c t).2 ∧ (c t).2 < 1) ↔ t ≠ 0 ∧ t ≠ 1

theorem intersection_of_crossing {X : Type*} [TopologicalSpace X] {B : Time × Time → X}
    {D : Set X} (emb : IsEmbedding B) (single : SingleProperArc B D) :
    ProperArcIntersection B D := by
  obtain ⟨c,ec,whole,boundary⟩ := single
  let a : C(Time,X) := ⟨B ∘ c,emb.continuous.comp ec.continuous⟩
  refine ⟨a,emb.comp ec,?_,?_⟩
  · change range (B ∘ c) = D ∩ range B
    rw [range_comp,whole,image_preimage_eq_inter_range]
  · rintro t h0 h1 ⟨p,hp,hit⟩
    have eq : p=c t := emb.injective hit
    have interior := (boundary t).mpr ⟨h0,h1⟩
    rw [eq] at hp
    exact hp.elim interior.2.2.1.ne' interior.2.2.2.ne

noncomputable def GeometricBandStatement : Prop :=
  ∀ (a : Bool → CircleMap) (b : Time × Time → Space) (i : Bool),
    (∀ e, IsEmbedding (a e)) → Disjoint (range (a false)) (range (a true)) →
    IsEmbedding b → (∀ e p, b p ∈ range (a e) ↔ p.1 = face e) →
    (∀ m, Polyhedral (marked (bandSum b a) b a m)) →
    SphereSeparated (range (a i)) (range (a (!i))) →
    (∃ H : Space ≃ₜ Space, H '' bandSum b a = roundCircle) →
    ∃ D : Set AmbientThreeSphere, Nonempty (equator ≃ₜ D) ∧ LocallyFlatSurface D ∧
      Separates D (finitePoint pole '' range (a i)) (finitePoint pole '' range (a (!i))) ∧
      SingleProperArc (finitePoint pole ∘ b) D

theorem charted_band_of_geometric (band : GeometricBandStatement) (sc : Schoenflies) :
    PolyhedralBandSphere := by
  intro a b i circles disj rect att poly split unk
  obtain ⟨D,shape,flat,sep,arc⟩ := band a b i circles disj rect att poly split unk
  obtain ⟨R,onto⟩ := sc D shape flat
  have back : R.symm '' D = equator := by rw [←onto,image_image]; simp
  obtain ⟨H,l,r,cut⟩ := chart_of_equatorial_separator sep
    ((range_nonempty (a i)).image _) ((range_nonempty (a (!i))).image _) R.symm back
  have cross := intersection_of_crossing ((finitePoint_openEmbedding pole).isEmbedding.comp rect) arc
  exact ⟨H,2,by norm_num,l,r,cut.symm ▸ cross⟩

theorem b07_from_sources (intv : LocalIntervalStraightening) (band : GeometricBandStatement)
    (sc : Schoenflies) : B07SpanSupply := b07_from_interval_source intv (charted_band_of_geometric band sc)

theorem theorem_one_from_sources (intv : LocalIntervalStraightening) (band : GeometricBandStatement)
    (sc : Schoenflies) : Manuscript.ManuscriptClaim := manuscript_of_B07 (b07_from_sources intv band sc)

end
end TrexagonTransfer.PlanarBand.Direct
