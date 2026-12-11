import TrexagonCompat
import TrexagonClassifiedFourContacts
import TrexagonDirectPhysicalFamily

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter Nondevelopable Chunk9 DirectSectors
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

theorem physical_site_enumeration {C B : ℝ}
    (cSite : C∈physicalSites K a t) (bSite : B∈physicalSites K a t)
    (line : ∀ s∈Icc a t, (∃ x : ℝ, K.curve s=edge (K.curve a) (K.curve t) x) ↔
      s=a ∨ s=C ∨ s=B ∨ s=t) :
    range (![C,B] : Fin 2 → ℝ)=physicalSites K a t := by
  ext s
  constructor
  · rintro ⟨k,rfl⟩
    fin_cases k
    · exact cSite
    · exact bSite
  · intro hs
    obtain ⟨x,_,hit⟩ := hs.2
    rcases (line s ⟨hs.1.1.le,hs.1.2.le⟩).mp ⟨x,hit⟩ with ha|hC|hB|ht
    · exact (hs.1.1.ne' ha).elim
    · exact ⟨0,hC.symm⟩
    · exact ⟨1,hB.symm⟩
    · exact (hs.1.2.ne ht).elim

theorem classified_two_site_cube {i : ℝ} (D : ContactRuling K a t)
    (sel : Selected K a t i) (rank : rulingDet K D.tracking.endpoint a≠0)
    (free : ¬HasTrefoilHexagon K)
    (unaligned : ¬Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)) :
    ∃ (F : WallData K a t) (C B : ℝ) (P : StationaryResolutionCube K a t 2),
      C∈physicalSites K a t ∧ B∈physicalSites K a t ∧ C<B ∧ F.x B<F.x C ∧ F.color B≠F.color C ∧
      (let L := orientedWallChart F C
       SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1)
         (curveCoordinate K L a 2) a C B t) ∧
      P.diagram.site=![C,B] ∧ ∃ R>P.amplitude, ∀ z : Fin 2 → ℝ, (∀ k, |z k|<R) →
        P.diagram.family.regularEdges (t,z) ∧ ((∀ k, z k≠0) → P.diagram.family.onlyJoins (t,z)) := by
  obtain ⟨F,C,B,cSite,bSite,order,inv,mixed,sector,line⟩ :=
    RankThreeReversal.classified_four_contacts D sel rank free unaligned
  have cover := physical_site_enumeration cSite bSite line
  obtain ⟨P,sites,_,R,inBox,regular⟩ := selected_two_site_physical_cube F sel order cover
    (fun _ => univ) (fun _ _ => univ_mem)
  exact ⟨F,C,B,P,cSite,bSite,order,inv,mixed,sector,sites,R,inBox,regular⟩

end
end Trefoil.OneHole.Extraction.DirectAligned
