import TrexagonCompat
import TrexagonPinningRulingFrame
import TrexagonSamplingWallSectors
import TrexagonRankThreeReversal

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Trefoil Trefoil.DirectSectors Trefoil.Nondevelopable Trefoil.OneHole.Extraction
open private oriented_coordinate from TrexagonSamplingWallSectors
noncomputable section

variable {K : AnalyticKnot} {a t : ℝ}

noncomputable def wallOrientation (F : WallData K a t) (C : ℝ) : ℝ := if F.speed C < 0 then -1 else 1

theorem wall_sector_form (F : WallData K a t) (C u s : ℝ) :
    let L := orientedWallChart F C
    rulingHeight F.toRulingFrame u (wallOrientation F C) (K.curve s-K.curve a) =
      curveCoordinate K L a 2 s - u*curveCoordinate K L a 1 s := by
  dsimp only
  rw [oriented_coordinate F C 2,oriented_coordinate F C 1]
  change (if F.speed C < 0 then (-1:ℝ) else 1)*(F.site 2 s-u*F.site 1 s)=_
  by_cases sign : F.speed C<0
  · simp [sign]
    ring
  · simp [sign]

theorem wall_sector_switch_data (F : WallData K a t) {C B : ℝ}
    (cSite : C ∈ physicalSites K a t) (bSite : B ∈ physicalSites K a t)
    (_order : C < B) (inverted : F.x B < F.x C) (mixed : F.color B ≠ F.color C)
    (sector : let L := orientedWallChart F C
      SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1)
        (curveCoordinate K L a 2) a C B t) :
    let k := wallOrientation F C
    let hB := rulingHeight F.toRulingFrame (F.x B) k
    let hC := rulingHeight F.toRulingFrame (F.x C) k
    k ≠ 0 ∧ 0 < k * F.speed C ∧ k * F.speed B < 0 ∧
    (0 < hB (deriv K.curve C) ∧ 0 < hC (deriv K.curve B)) ∧
    (∀ s ∈ Icc a C, hB (K.curve s-K.curve a) ≤ 0) ∧
    (∀ s ∈ Icc C t, 0 ≤ hB (K.curve s-K.curve a)) ∧
    (∀ s ∈ Icc a B, hC (K.curve s-K.curve a) ≤ 0) ∧
    (∀ s ∈ Icc B t, 0 ≤ hC (K.curve s-K.curve a)) := by
  let L := orientedWallChart F C
  let R := curveCoordinate K L a
  let k := wallOrientation F C
  have zeroCoord : R 0 = F.site 0 := by
    rw [show R 0=_ from oriented_coordinate F C 0]
    simp
  have xB : R 0 B = F.x B := zeroCoord ▸ (F.toRulingFrame.hit_coordinates (F.hit B bSite)).1
  have xC : R 0 C = F.x C := zeroCoord ▸ (F.toRulingFrame.hit_coordinates (F.hit C cSite)).1
  have early s (hs : s ∈ Icc a C) :
      R 2 s-F.x B*R 1 s ≤ 0 ∧ R 2 s-F.x C*R 1 s ≤ 0 := by
    simpa only [←xB,←xC] using! sector.early s hs
  have late s (hs : s ∈ Icc B t) :
      0 ≤ R 2 s-F.x B*R 1 s ∧ 0 ≤ R 2 s-F.x C*R 1 s := by
    simpa only [←xB,←xC] using! sector.late s hs
  have middle s (hs : s ∈ Ioo C B) :
      0 ≤ R 2 s-F.x B*R 1 s ∧ R 2 s-F.x C*R 1 s ≤ 0 := by
    have bounds : R 0 B * R 1 s ≤ R 2 s ∧ R 2 s ≤ R 0 C * R 1 s :=
      (sector.middle s hs).2
    rw [xB,xC] at bounds
    exact ⟨sub_nonneg.mpr bounds.1,sub_nonpos.mpr bounds.2⟩
  obtain ⟨e,kind,sp,sn⟩ := RankThreeReversal.normalize_mixed_speeds (F.nonzero C cSite)
    (F.nonzero B bSite) F.endNonzero (Ne.symm mixed)
  have eq : e=k := by
    rcases kind with rfl|rfl
    · have n : ¬F.speed C<0 := not_lt_of_ge (show 0<F.speed C by simpa using! sp).le
      simp [k,wallOrientation,n]
    · have n : F.speed C<0 := by simpa using! sp
      simp [k,wallOrientation,n]
  subst e
  have nz : k ≠ 0 := fun eq => by simp [eq] at sp
  have dc := rulingHeight_tangent F.toRulingFrame (F.x B) k C (F.x C) (F.speed C) (F.tangent C cSite)
  have db := rulingHeight_tangent F.toRulingFrame (F.x C) k B (F.x B) (F.speed B) (F.tangent B bSite)
  refine ⟨nz,sp,sn,⟨dc ▸ mul_pos sp (sub_pos.mpr inverted),
      db ▸ mul_pos_of_neg_of_neg sn (sub_neg.mpr inverted)⟩,?_,?_,?_,?_⟩
  · intro s hs
    rw [wall_sector_form]
    exact (early _ hs).1
  · intro s hs
    rw [wall_sector_form]
    rcases lt_or_ge s B with sb|bs
    · rcases eq_or_lt_of_le hs.1 with eq|cs
      · rw [←eq]
        have m := sector.axis C ⟨cSite.1.1.le,cSite.1.2.le⟩
        obtain ⟨y,z⟩ := m.mpr (Or.inr (Or.inl rfl))
        simp [y,z]
      · exact (middle s ⟨cs,sb⟩).1
    · exact (late s ⟨bs,hs.2⟩).1
  · intro s hs
    rw [wall_sector_form]
    rcases le_or_gt s C with sc|cs
    · exact (early s ⟨hs.1,sc⟩).2
    · rcases eq_or_lt_of_le hs.2 with eq|sb
      · rw [eq]
        have m := sector.axis B ⟨bSite.1.1.le,bSite.1.2.le⟩
        obtain ⟨y,z⟩ := m.mpr (Or.inr (Or.inr (Or.inl rfl)))
        simp [y,z]
      · exact (middle s ⟨cs,sb⟩).2
  · intro s hs
    rw [wall_sector_form]
    exact (late _ hs).2

theorem oriented_corner_signs (F : WallData K a t) (C site : ℝ) (normal : Space)
    (amp side : ℝ)
    (positive : 0 < amp*(F.coord 2 normal-F.x site*F.coord 1 normal) ↔ side<0)
    (negative : amp*(F.coord 2 normal-F.x site*F.coord 1 normal)<0 ↔ 0<side) :
    let k := wallOrientation F C
    let h := rulingHeight F.toRulingFrame (F.x site) k
    (0 < amp*h normal ↔ k*side<0) ∧ (amp*h normal<0 ↔ 0<k*side) := by
  change (0 < amp*((if F.speed C<0 then (-1:ℝ) else 1)*(F.coord 2 normal-F.x site*F.coord 1 normal))
     ↔ (if F.speed C<0 then (-1:ℝ) else 1)*side<0) ∧ _
  by_cases hc : F.speed C<0
  · simp only [hc,if_true,neg_one_mul,wallOrientation,rulingHeight,ContinuousLinearMap.smul_apply,
      smul_eq_mul,ContinuousLinearMap.sub_apply,mul_neg,neg_lt_zero,neg_pos]
    exact ⟨negative,positive⟩
  · simpa [wallOrientation,rulingHeight,hc] using! And.intro positive negative

end
end TrexagonTransfer.MarkedBandBall.DirectPin
