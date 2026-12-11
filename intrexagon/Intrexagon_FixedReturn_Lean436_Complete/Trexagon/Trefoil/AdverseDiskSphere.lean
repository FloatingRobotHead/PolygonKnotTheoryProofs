import TrexagonCompat
import Trefoil.AdversePrivateSides
import Trefoil.PhysicalDiskCrossing

namespace Trefoil.FocusCases
open Set Metric Filter Cone OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section

theorem FocalInteriorGeometry.trefoil_of_split_unknot_clean_disk
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (knotted : ¬IsUnknot (range K.curve)) (selected : Chunk9.Selected K a t c)
    {ρ : ℝ} (pos : 0<ρ)
    (disk_of_unknot : ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E → C.i=c → ∀ᶠ s in 𝓝[<] E.b,
      s∈Ioo E.p E.b → IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s true)) (range (C.smoothingCircle s false)) →
      C.HasCleanDisk s) :
    HasTrefoilHexagon K := by
  apply D.trefoil_of_split_unknot_band_sphere_near knotted selected pos
  intro E C loc ci
  have localSphere := C.band_sphere_from_disk_near.filter_mono
    (nhdsWithin_mono _ (show Iio E.b⊆{E.b}ᶜ from fun _ h => ne_of_lt h))
  filter_upwards [disk_of_unknot E C loc ci,localSphere] with s supply sphere
  exact fun hs unk emb circles surgery split => sphere (supply hs unk emb circles surgery split)

end
end Trefoil.FocusCases
