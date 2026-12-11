import TrexagonCompat
import NondevelopableBoxReturnTrace
import NondevelopableComparisonPersistence

namespace Trefoil.Nondevelopable.RulingFrame
open Set Filter Metric
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

noncomputable def longitudinalStation (m : ℝ) (X : Space) : ℝ :=
  F.coord 0 (X-K.curve a)+m*F.coord 1 (X-K.curve a)

noncomputable def chordDenominator (m : ℝ) (ends : Space × Space) : ℝ :=
  F.longitudinalStation m ends.2-F.longitudinalStation m ends.1

theorem chordDenominator_eq (m : ℝ) (ends : Space × Space) :
    F.chordDenominator m ends=F.coord 0 (ends.2-ends.1)+m*F.coord 1 (ends.2-ends.1) := by
  have sub : ends.2-ends.1=(ends.2-K.curve a)-(ends.1-K.curve a) := by abel
  simp only [chordDenominator,longitudinalStation,sub,map_sub]
  ring

noncomputable def fixedFaceFractions (m p r c : ℝ) (ends : Space × Space) : C(Time,ℝ) :=
  ⟨fun v => (p+r*(2*(v:ℝ)-1)-F.longitudinalStation m ends.1)/max c (F.chordDenominator m ends),
    by fun_prop⟩

noncomputable def fixedFaceScreen (m p r c l z : ℝ) (ends : Space × Space) : C(Time,ℂ) :=
  chordGraph (F.coord 1 (ends.1-K.curve a)) (F.coord 2 (ends.1-K.curve a))
    (F.coord 1 (ends.2-K.curve a)) (F.coord 2 (ends.2-K.curve a))
    l z p (F.fixedFaceFractions m p r c ends)

theorem fixedFaceFractions_continuous (m p r : ℝ) {c : ℝ} (cp : 0<c) :
    Continuous (F.fixedFaceFractions m p r c) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun v : (Space × Space) × Time =>
    (p+r*(2*(v.2:ℝ)-1)-F.longitudinalStation m v.1.1)/max c (F.chordDenominator m v.1))
  have positive (v : (Space × Space) × Time) : max c (F.chordDenominator m v.1)≠0 :=
    (cp.trans_le (le_max_left ..)).ne'
  have lc : Continuous (F.longitudinalStation m) :=
    ((F.coord 0).continuous.comp (continuous_id.sub continuous_const)).add
      (continuous_const.mul ((F.coord 1).continuous.comp (continuous_id.sub continuous_const)))
  have dc : Continuous (F.chordDenominator m) :=
    (lc.comp continuous_snd).sub (lc.comp continuous_fst)
  apply Continuous.div _ (continuous_const.max (dc.comp continuous_fst)) positive
  exact (continuous_const.add
    (continuous_const.mul ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      continuous_const))).sub (lc.comp continuous_fst.fst)

theorem fixedFaceScreen_continuous (m p r l z : ℝ) {c : ℝ} (cp : 0<c) :
    Continuous (F.fixedFaceScreen m p r c l z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have fractions : Continuous (fun v : (Space × Space) × Time =>
      F.fixedFaceFractions m p r c v.1 v.2) :=
    continuous_eval.comp ((F.fixedFaceFractions_continuous m p r cp).comp continuous_fst |>.prodMk continuous_snd)
  dsimp only [fixedFaceScreen,chordGraph,ContinuousMap.coe_mk]
  unfold comparisonScreen
  fun_prop

theorem fixedFaceFractions_station (m p r : ℝ) {c : ℝ} (cp : 0<c)
    (ends : Space × Space) (den : c<F.chordDenominator m ends) (v : Time) :
    (1-F.fixedFaceFractions m p r c ends v)*F.coord 0 (ends.1-K.curve a)+
      F.fixedFaceFractions m p r c ends v*F.coord 0 (ends.2-K.curve a)+
      m*((1-F.fixedFaceFractions m p r c ends v)*F.coord 1 (ends.1-K.curve a)+
        F.fixedFaceFractions m p r c ends v*F.coord 1 (ends.2-K.curve a)) =
      p+r*(2*(v:ℝ)-1) := by
  have nonzero : F.chordDenominator m ends≠0 := (cp.trans den).ne'
  have rearrange (q : ℝ) : (1-q)*F.coord 0 (ends.1-K.curve a)+q*F.coord 0 (ends.2-K.curve a)+
      m*((1-q)*F.coord 1 (ends.1-K.curve a)+q*F.coord 1 (ends.2-K.curve a))=
      F.longitudinalStation m ends.1+q*F.chordDenominator m ends := by
    unfold chordDenominator longitudinalStation
    ring
  rw [rearrange]
  dsimp only [fixedFaceFractions,ContinuousMap.coe_mk]
  rw [max_eq_right den.le,div_mul_cancel₀ _ nonzero]
  ring

theorem fixedFaceScreen_mark (m p r l z : ℝ) (rn : r≠0) (ln : l≠0) (zn : z≠0)
    {c : ℝ} (cp : 0<c) (ends : Space × Space) (den : c<F.chordDenominator m ends)
    (v : Time) :
    (F.comparisonChart m p r l z rn ln zn).symm
        (v.val,F.fixedFaceScreen m p r c l z ends v)=
      edge ends.1 ends.2 (F.fixedFaceFractions m p r c ends v) :=
  F.comparisonChart_chord m p r l z rn ln zn ends.1 ends.2
    (F.fixedFaceFractions m p r c ends) (F.fixedFaceFractions_station m p r cp ends den) v

theorem fixedFaceScreen_unique (m p r l z : ℝ) (rn : r≠0) (ln : l≠0) (zn : z≠0)
    {c : ℝ} (cp : 0<c) (ends : Space × Space) (den : c<F.chordDenominator m ends)
    (fraction : C(Time,ℝ)) (screen : C(Time,ℂ))
    (mark : ∀ v, (F.comparisonChart m p r l z rn ln zn).symm (v.val,screen v)=
      edge ends.1 ends.2 (fraction v)) :
    fraction=F.fixedFaceFractions m p r c ends ∧
      screen=F.fixedFaceScreen m p r c l z ends := by
  have tr : F.coord 0 (ends.2-ends.1)+m*F.coord 1 (ends.2-ends.1)≠0 := by
    rw [←F.chordDenominator_eq]
    exact (cp.trans den).ne'
  have inj := F.comparisonChart_chord_station_injective m p r l z rn ln zn ends.1 ends.2 tr
  have fractions : fraction=F.fixedFaceFractions m p r c ends := by
    ext v
    apply inj
    change (F.comparisonChart m p r l z rn ln zn (edge ends.1 ends.2 (fraction v))).1=
      (F.comparisonChart m p r l z rn ln zn
        (edge ends.1 ends.2 (F.fixedFaceFractions m p r c ends v))).1
    rw [←mark v,Homeomorph.apply_symm_apply,
      ←F.fixedFaceScreen_mark m p r l z rn ln zn cp ends den v,Homeomorph.apply_symm_apply]
  refine ⟨fractions,?_⟩
  ext v
  have equality : (F.comparisonChart m p r l z rn ln zn).symm (v.val,screen v)=
      (F.comparisonChart m p r l z rn ln zn).symm
        (v.val,F.fixedFaceScreen m p r c l z ends v) := by
    calc
      _ = edge ends.1 ends.2 (fraction v) := mark v
      _ = edge ends.1 ends.2 (F.fixedFaceFractions m p r c ends v) := by rw [fractions]
      _ = _ := (F.fixedFaceScreen_mark m p r l z rn ln zn cp ends den v).symm
  exact congrArg Prod.snd ((F.comparisonChart m p r l z rn ln zn).symm.injective equality)

end
end Trefoil.Nondevelopable.RulingFrame
