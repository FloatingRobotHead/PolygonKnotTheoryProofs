import TrexagonCompat
import TrexagonKnotSampling
import TrexagonSamplingWallSectors

namespace Trefoil.RankThreeReversal
open Set DirectSectors Nondevelopable OneHole.Extraction
open private oriented_coordinate from TrexagonSamplingWallSectors
noncomputable section

variable {K : AnalyticKnot} {a d : ℝ}

theorem oriented_sampling_marks (F : WallData K a d) {C B : ℝ}
    (hC : C ∈ physicalSites K a d) (hB : B ∈ physicalSites K a d)
    (cb : C<B) (inv : F.x B<F.x C) (mixed : F.color B ≠ F.color C) :
    let R := curveCoordinate K (orientedWallChart F C) a
    SamplingMarks (R 0) (R 1) (R 2) a C B d (F.x B) (F.x C) := by
  let R := curveCoordinate K (orientedWallChart F C) a
  let sign : ℝ := if F.speed C<0 then -1 else 1
  have h0 : R 0 = F.site 0 := by rw [show R 0 = _ from oriented_coordinate F C 0]; simp
  have h1 (s : ℝ) : R 1 s = sign*F.site 1 s := by
    rw [show R 1 = _ from oriented_coordinate F C 1]
    by_cases h : F.speed C<0 <;> simp [sign,h]
  have h2 (s : ℝ) : R 2 s = sign*F.site 2 s := by
    rw [show R 2 = _ from oriented_coordinate F C 2]
    by_cases h : F.speed C<0 <;> simp [sign,h]
  have sn : sign ≠ 0 := by by_cases h : F.speed C<0 <;> simp [sign,h]
  obtain ⟨ε,kind,cpos,bneg⟩ := normalize_mixed_speeds (F.nonzero C hC)
    (F.nonzero B hB) F.endNonzero (Ne.symm mixed)
  have es : ε=sign := by
    rcases kind with rfl|rfl
    · have hc : ¬F.speed C < 0 := not_lt_of_ge (show 0 < F.speed C by simpa using! cpos).le
      simp [sign,hc]
    · have hc : F.speed C < 0 := by simpa using! cpos
      simp [sign,hc]
  subst ε
  have coords {s x : ℝ} (hit : K.curve s=edge (K.curve a) (K.curve d) x) :
      R 0 s=x ∧ R 1 s=0 ∧ R 2 s=0 := by
    obtain ⟨hx,hy,hz⟩ := F.toRulingFrame.hit_coordinates hit
    exact ⟨by rw [h0]; exact hx,by rw [h1,hy,mul_zero],by rw [h2,hz,mul_zero]⟩
  have tan {s x v : ℝ} (T : TangentAt K (K.curve d-K.curve a) F.U F.W s x v) :
      HasDerivAt (R 1) (sign*v) s ∧ HasDerivAt (R 2) (x*(sign*v)) s := by
    have t := F.toRulingFrame.tangent_coordinates T
    have dy : HasDerivAt (F.site 1) v s :=
      t.1 ▸ ((F.site_smooth 1).differentiable (by norm_num) s).hasDerivAt
    have dz : HasDerivAt (F.site 2) (x*v) s :=
      t.2 ▸ ((F.site_smooth 2).differentiable (by norm_num) s).hasDerivAt
    rw [funext h1,funext h2]
    exact ⟨dy.const_mul sign,by simpa [mul_left_comm] using! dz.const_mul sign⟩
  exact ⟨hC.1.1,cb,hB.1.2,F.turn,(F.frac B hB).1,inv,(F.frac C hC).2,
    coords (by simp [edge]),coords (F.hit C hC),coords (F.hit B hB),coords (by simp [edge]),
    ⟨_,mul_ne_zero sn F.anchorNonzero,tan F.anchorTangent⟩,
    ⟨_,cpos,tan (F.tangent C hC)⟩,⟨_,bneg,tan (F.tangent B hB)⟩,
    ⟨_,mul_ne_zero sn F.endNonzero,tan F.endTangent⟩⟩

theorem wall_sampling_exclusions (F : WallData K a d) {C B : ℝ}
    (hC : C ∈ physicalSites K a d) (hB : B ∈ physicalSites K a d)
    (cb : C<B) (inv : F.x B<F.x C) (mixed : F.color B ≠ F.color C)
    (no : ¬HasTrefoilHexagon K) : WallSamplingExclusions F C B := by
  let L := orientedWallChart F C
  let E : Space ≃ᵃ[ℝ] Space := (AffineEquiv.vaddConst ℝ (K.curve a)).symm.trans
    (L.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm).toAffineEquiv
  let J := affineKnot K E
  have m : SamplingMarks (ordinate J 0) (ordinate J 1) (ordinate J 2)
      a C B d (F.x B) (F.x C) := oriented_sampling_marks F hC hB cb inv mixed
  have noJ : ¬HasTrefoilHexagon J := fun h => no ((hasTrefoilHexagon_affine_iff K E).mp h)
  obtain ⟨forward,rev⟩ := four_tests_both_orientations J m noJ
  obtain ⟨outer,early,late,middle⟩ := exclusions_on_original_arcs forward rev
  exact ⟨outer,early,late,middle⟩

end
end Trefoil.RankThreeReversal
