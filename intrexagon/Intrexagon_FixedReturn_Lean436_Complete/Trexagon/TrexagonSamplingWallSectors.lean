import TrexagonCompat
import NondevelopableComparisonWall
import TrexagonDirectCurveSectors

namespace Trefoil.DirectSectors
open Set Nondevelopable OneHole.Extraction
noncomputable section

variable {K : AnalyticKnot} {a d : ℝ}

noncomputable def orientedWallChart (F : WallData K a d) (C : ℝ) : Space ≃L[ℝ] (Fin 3 → ℝ) :=
  F.toRulingFrame.coordinatesEquiv.trans
    (ContinuousLinearEquiv.piCongrRight (fun i : Fin 3 =>
      if i≠0 ∧ F.speed C<0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ))

structure WallSamplingExclusions (F : WallData K a d) (C B : ℝ) : Prop where
  outerSlope : ∀ s, s∈Ioo a C ∨ s∈Ioo B d →
    curveCoordinate K (orientedWallChart F C) a 1 s ≠ 0 →
    ¬(F.x B < curveCoordinate K (orientedWallChart F C) a 2 s / curveCoordinate K (orientedWallChart F C) a 1 s ∧
      curveCoordinate K (orientedWallChart F C) a 2 s / curveCoordinate K (orientedWallChart F C) a 1 s < F.x C)
  earlyTop : ∀ s∈Ioo a C,
    ¬(0 < curveCoordinate K (orientedWallChart F C) a 2 s - F.x B*curveCoordinate K (orientedWallChart F C) a 1 s ∧
      0 < curveCoordinate K (orientedWallChart F C) a 2 s - F.x C*curveCoordinate K (orientedWallChart F C) a 1 s)
  lateBottom : ∀ s∈Ioo B d,
    ¬(curveCoordinate K (orientedWallChart F C) a 2 s - F.x B*curveCoordinate K (orientedWallChart F C) a 1 s < 0 ∧
      curveCoordinate K (orientedWallChart F C) a 2 s - F.x C*curveCoordinate K (orientedWallChart F C) a 1 s < 0)
  middleSlope : ∀ s∈Ioo C B, 0 < curveCoordinate K (orientedWallChart F C) a 1 s →
    F.x B ≤ curveCoordinate K (orientedWallChart F C) a 2 s / curveCoordinate K (orientedWallChart F C) a 1 s ∧
    curveCoordinate K (orientedWallChart F C) a 2 s / curveCoordinate K (orientedWallChart F C) a 1 s ≤ F.x C

private theorem oriented_coordinate (F : WallData K a d) (C : ℝ) (i : Fin 3) :
    curveCoordinate K (orientedWallChart F C) a i =
      if i≠0 ∧ F.speed C<0 then -F.site i else F.site i := by
  funext s
  by_cases h : i≠0 ∧ F.speed C<0
  · simp [curveCoordinate,orientedWallChart,h,RulingFrame.site]
  · simp [curveCoordinate,orientedWallChart,h,RulingFrame.site]

theorem wall_sectors_of_sampling_exclusions
    (F : WallData K a d) {C B : ℝ} (hC : C∈physicalSites K a d) (hB : B∈physicalSites K a d)
    (CB : C<B) (inverted : F.x B<F.x C)
    (allTangent : ∀ s x, K.curve s=edge (K.curve a) (K.curve d) x →
      ∃ v, v≠0 ∧ TangentAt K (K.curve d-K.curve a) F.U F.W s x v)
    (ordered : ∀ i∈physicalSites K a d, ∀ j∈physicalSites K a d,
      F.color i=F.color j → F.x i<F.x j → i<j)
    (excluded : WallSamplingExclusions F C B) :
    let L := orientedWallChart F C
    SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1) (curveCoordinate K L a 2) a C B d ∧
      ∀ s ∈ Icc a d, (∃ x : ℝ, K.curve s=edge (K.curve a) (K.curve d) x) ↔
        s=a ∨ s=C ∨ s=B ∨ s=d := by
  let G := F.toRulingFrame
  let L := orientedWallChart F C
  have atD := G.hit_coordinates (j:=d) (p:=1) (by simp [edge])
  have axis : L (K.curve d-K.curve a) = ![1,0,0] := by
    funext i
    change curveCoordinate K L a i d = _
    rw [oriented_coordinate]
    fin_cases i <;> by_cases h : F.speed C<0 <;>
      simp [h,show F.site 0 d=1 from atD.1,show F.site 1 d=0 from atD.2.1,
        show F.site 2 d=0 from atD.2.2]
  have derivatives {s x v : ℝ} (tan : TangentAt K (K.curve d-K.curve a) F.U F.W s x v) :
      HasDerivAt (G.site 1) v s ∧ HasDerivAt (G.site 2) (x*v) s := by
    have eq := G.tangent_coordinates tan
    exact ⟨eq.1 ▸ ((G.site_smooth 1).differentiable (by norm_num) s).hasDerivAt,
      eq.2 ▸ ((G.site_smooth 2).differentiable (by norm_num) s).hasDerivAt⟩
  have posC : 0 < deriv (curveCoordinate K L a 1) C := by
    obtain ⟨dy,_⟩ := derivatives (F.tangent C hC)
    have atC : deriv (F.site 1) C = F.speed C := dy.deriv
    rw [oriented_coordinate]
    by_cases h : F.speed C<0
    · have negAtC : deriv (-F.site 1) C = -F.speed C := dy.neg.deriv
      simp [h,negAtC]
    · simpa [h,atC] using! lt_of_le_of_ne (le_of_not_gt h) (F.nonzero C hC).symm
  apply curve_sectors_of_sampling_exclusions axis F.anchor F.turn hC.1.1 CB hB.1.2
    (F.frac B hB).1 inverted (F.frac C hC).2 (F.hit C hC) (F.hit B hB) _ posC F.color _
    excluded.outerSlope excluded.earlyTop excluded.lateBottom excluded.middleSlope
  · intro s _ x hit
    obtain ⟨v,nz,tan⟩ := allTangent s x hit
    obtain ⟨dy,dz⟩ := derivatives tan
    rw [oriented_coordinate,oriented_coordinate]
    by_cases h : F.speed C<0
    · refine ⟨-v,neg_ne_zero.mpr nz,?_,?_⟩
      · simpa [h] using! dy.neg
      · simpa [h] using! dz.neg
    · exact ⟨v,nz,by simpa [h] using! dy,by simpa [h] using! dz⟩
  · intro i hi j hj u hu v hv ih jh eq lt
    have isite : i∈physicalSites K a d := ⟨hi,u,hu,ih⟩
    have jsite : j∈physicalSites K a d := ⟨hj,v,hv,jh⟩
    have ix : F.x i=u := (G.hit_coordinates (F.hit i isite)).1.symm.trans (G.hit_coordinates ih).1
    have jx : F.x j=v := (G.hit_coordinates (F.hit j jsite)).1.symm.trans (G.hit_coordinates jh).1
    exact ordered i isite j jsite eq (by simpa [ix,jx] using! lt)

end
end Trefoil.DirectSectors
