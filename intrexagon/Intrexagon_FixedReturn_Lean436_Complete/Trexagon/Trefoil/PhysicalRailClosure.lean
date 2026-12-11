import TrexagonCompat
import Trefoil.RegularBandSphere
import MarkedChordFamily

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private strand_in_disk from CrossingBands
open private railClosure_image from Trefoil.RegularBandSphere

noncomputable def cylinderExterior (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) : Set (ℝ × ℂ) :=
  D ⁻¹' S ∩ {p | p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖}

private theorem exterior_compact (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} (cs : IsCompact S) :
    IsCompact (cylinderExterior D S) := by
  apply (D.isCompact_preimage.mpr cs).inter_right
  exact (isClosed_le continuous_fst continuous_const).union
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd.norm))

theorem railClosure_of_cylinder_trace (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) {k : ℝ}
    (small : |k|<1/4)
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z)) :
    railClosure D (cylinderExterior D S) k=S := by
  ext x
  constructor
  · rintro (⟨p,hp,rfl⟩|h)
    · exact hp.1
    · obtain ⟨e,z,rfl⟩ := mem_iUnion.mp h
      cases e
      · simpa [boundaryRail,chordBand] using! (trace z 0 (by simp)).mpr (.inl rfl)
      · simpa [boundaryRail,chordBand] using! (trace z _ (strand_in_disk small z).le).mpr (.inr rfl)
  · intro hx
    let p := D.symm x
    have dx : D p=x := D.apply_symm_apply _
    by_cases out : p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖
    · exact .inl ⟨p,⟨(show D p∈S from dx ▸ hx),out⟩,dx⟩
    push_neg at out
    let z : Time := ⟨p.1,out.1.le,out.2.1.le⟩
    have inside : D (z.val,p.2)∈S := dx ▸ hx
    right
    rcases (trace z p.2 out.2.2.le).mp inside with h|h
    · refine mem_iUnion.mpr ⟨false,z,?_⟩
      apply Eq.trans (congrArg D (?_ : boundaryRail k false z=p)) dx
      calc
        _ = (p.1,(0:ℂ)) := by simp [boundaryRail,chordBand,z]
        _ = (p.1,p.2) := congrArg (Prod.mk p.1) h.symm
    · refine mem_iUnion.mpr ⟨true,z,?_⟩
      apply Eq.trans (congrArg D (?_ : boundaryRail k true z=p)) dx
      calc
        _ = (p.1,crossingStrand k z) := by simp [boundaryRail,chordBand,z]
        _ = (p.1,p.2) := congrArg (Prod.mk p.1) h.symm

private theorem exterior_in_band_smoothing (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) {k : ℝ}
    (small : |k|<1/4) : D '' cylinderExterior D S ⊆ bandSmoothing (D ∘ chordBand k) S := by
  rintro _ ⟨p,⟨hs,out⟩,rfl⟩
  by_cases inBand : D p∈range (D ∘ chordBand k)
  · obtain ⟨⟨z,u⟩,eq⟩ := inBand
    have coord := D.injective eq
    have transverse : ‖(chordBand k (z,u)).2‖<1 := by
      change ‖(u.val:ℂ)*crossingStrand k z‖<1
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans_lt (strand_in_disk small z)
    rw [←coord] at out
    refine .inr ⟨(z,u),?_,eq⟩
    rcases out with h|h|h
    · exact .inl (Subtype.ext (le_antisymm h z.property.1))
    · exact .inr (Subtype.ext (le_antisymm z.property.2 h))
    · exact (not_lt_of_ge h transverse).elim
  · exact .inl ⟨hs,inBand⟩

theorem crossing_on_original_exterior (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} (cs : IsCompact S)
    (W : Space ≃ₜ Space) {k j r c : ℝ} (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖W x‖≠r)
    (core : ∀ z : Time, ‖W (D (bandCoreCoordinates k (z.val,0)))‖=r ↔ z.val=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D (bandCoreCoordinates k p))‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic S (railClosure D (cylinderExterior D S) j) := by
  let O := cylinderExterior D S
  have move := isotopic_crossing_of_transverse_band_core (D.trans W) O (exterior_compact D cs)
    nk sk sj lo hi rp hc core (fun z endFace u => clear _ (.inr ⟨(z,u),endFace,rfl⟩))
    (fun p hp => ⟨hp.2,clear _ (exterior_in_band_smoothing D S sk ⟨p,hp,rfl⟩)⟩) der trans
  have back (v : ℝ) : W.symm '' railClosure (D.trans W) O v=railClosure D O v := by
    rw [railClosure_image]
    have eq : (D.trans W).trans W.symm=D := Homeomorph.ext (fun x => W.symm_apply_apply (D x))
    rw [eq]
  have iso := OneHole.Extraction.CurvedModel.ambient_image W.symm move
  rw [back,back,railClosure_of_cylinder_trace D S sk trace] at iso
  exact iso

theorem MarkedCrossingChart.original_exterior_near {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝 E.b, let O := cylinderExterior (C.box s) (E.D.family s)
      IsCompact O ∧ railClosure (C.box s) O (C.height s)=E.D.family s ∧
      C.box s '' O ⊆ bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) := by
  have hs : E.b∈Ioo E.L E.R := ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [isOpen_Ioo.mem_nhds hs,small,C.cylinder_trace] with s inside sk trace
  dsimp only
  have comp : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self inside)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  exact ⟨exterior_compact _ comp,railClosure_of_cylinder_trace _ _ sk trace,exterior_in_band_smoothing _ _ sk⟩

end
end Trefoil.Tangle
