import TrexagonCompat
import Trefoil.CubeCrossingCoordinates
import Trefoil.PhysicalBandSphereData

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Metric CylinderGluing Tangle
open private sourceRail returnRail band_return face_independent from Trefoil.PhysicalSwitchSurgery
open private strand_in_disk from CrossingBands
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
local notation "S" => Site (K:=K) (a:=a) (d:=d)
variable {O : Site (K:=K) (a:=a) (d:=d) → Set Space} {B : F.SimultaneousBoxes L U O} {E : F.OrderedSites}

private theorem signed_small (b : Bool) : |signedElbowHeight b|<1/4 := by
  cases b <;> norm_num [signedElbowHeight,abs_div]

private theorem signed_ne (b : Bool) : signedElbowHeight b≠0 := by
  cases b <;> norm_num [signedElbowHeight]

private theorem signed_model (b : Bool) : Relative 0 (crossingStrand (signedElbowHeight b)) 0 (halfTurn b) {0,1} := by
  have h := crossing_strand_model (signed_small b) (signed_ne b)
  cases b <;> norm_num [signedElbowHeight] at h ⊢ <;> exact h

theorem resolution_compact (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites) (u : S → Bool) :
    IsCompact (B.resolution E u) := by
  letI : Fintype S := Fintype.ofEquiv (Fin E.m) E.returned
  apply IsCompact.union
  · apply isCompact_iUnion; intro k
    apply isCompact_range; apply continuous_iff_continuousAt.mpr; intro s
    exact (F.exteriorPiece_strict_derivative (B.sourceIntervals E 0) (B.returnIntervals E) k s).continuousAt.comp
      continuous_subtype_val.continuousAt
  · apply isCompact_iUnion; intro j
    apply IsCompact.union <;> apply isCompact_range <;> unfold strand slabPoint <;> fun_prop

theorem OrdinaryCubeChart.same_exterior {j : S} (M : B.OrdinaryCubeChart E j) (u v : S → Bool)
    (agree : ∀ k, k≠j → u k=v k) :
    cylinderExterior M.box (B.resolution E u) = cylinderExterior M.box (B.resolution E v) := by
  have one (u v : S → Bool) (same : ∀ k, k≠j → u k=v k) {p : ℝ × ℂ}
      (hx : M.box p∈B.resolution E u) (off : p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) :
      M.box p∈B.resolution E v := by
    rcases hx with exterior|localTrace
    · exact .inl exterior
    obtain ⟨k,hk⟩ := mem_iUnion.mp localTrace
    right; apply mem_iUnion.mpr; refine ⟨k,?_⟩
    rcases eq_or_ne k j with rfl|ne
    · rcases hk with src|⟨z,hz⟩
      · exact .inl src
      · have rail (c : Bool) : M.box (z.val,crossingStrand (signedElbowHeight c) z)=
            strand (B.data k).model.box 0 1 (returnRail c) z := by
          simpa [chordBand] using! (M.material c (z,1)).trans (band_return B k c z)
        have eq := M.box.injective ((rail (u k)).trans hz)
        rw [←eq] at off
        have atEnd : z=0 ∨ z=1 := by
          rcases off with lo|hi|far
          · exact .inl (Subtype.ext (le_antisymm lo z.property.1))
          · exact .inr (Subtype.ext (le_antisymm z.property.2 hi))
          · exact (not_lt_of_ge far (strand_in_disk (signed_small _) z)).elim
        exact .inr ⟨z,(band_return B k (v k) z).symm.trans
          ((face_independent B k (v k) (u k) (z,1) atEnd).trans ((band_return B k (u k) z).trans hz))⟩
    · simpa only [same k ne] using! hk
  exact Subset.antisymm (fun _ h => ⟨one u v agree h.1 h.2,h.2⟩)
    (fun _ h => ⟨one v u (fun k ne => (agree k ne).symm) h.1 h.2,h.2⟩)

theorem OrdinaryCubeChart.switch_from_sphere {j : S} (M : B.OrdinaryCubeChart E j) (u v : S → Bool)
    (flip : u j≠v j) (agree : ∀ k, k≠j → u k=v k)
    (Sph : TransverseBandSphere M.box (signedElbowHeight (u j)) (B.resolution E u)) :
    AmbientIsotopic (B.resolution E u) (B.resolution E v) := by
  have lt := signed_small (u j)
  have rt := signed_small (v j)
  have ln := signed_ne (u j)
  have lmodel := signed_model (u j)
  have rmodel := signed_model (v j)
  have compact := B.resolution_compact E u
  have target := railClosure_of_cylinder_trace M.box (B.resolution E v) rt (M.trace v)
  rw [←M.same_exterior u v agree] at target
  rw [←target]
  by_cases hu : u j=false
  · have hv : v j=true := by cases h : v j <;> simp_all
    rw [hu] at lmodel; rw [hv] at rmodel
    exact crossing_on_original_exterior_of_spanning_arc M.box compact Sph.chart ln lt rt
      (by simpa only [hu] using! lmodel) (by simpa only [hv] using! rmodel) (M.trace u)
      Sph.pos Sph.misses Sph.spanning Sph.regular Sph.transverse
  · have lu : u j=true := by cases h : u j <;> simp_all
    have hv : v j=false := by cases h : v j <;> simp_all
    rw [lu] at lmodel; rw [hv] at rmodel
    exact crossing_on_original_exterior_from_positive M.box compact Sph.chart ln lt rt
      (by simpa only [lu] using! lmodel) (by simpa only [hv] using! rmodel) (M.trace u)
      Sph.pos Sph.misses Sph.spanning Sph.regular Sph.transverse

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
