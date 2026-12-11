import TrexagonCompat
import NondevelopableUniformTrace

namespace Trefoil.Nondevelopable
open Set Filter Metric GraphMetric CylinderGluing IntervalPartition OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
open private affine_mem from NondevelopableWallMetric
noncomputable section

namespace WallData.SimultaneousBoxes
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O)

private theorem denominator_eventually : ∀ᶠ h in 𝓝 (0:ℝ),
    ∀ j : WallData.Site (K:=K) (a:=a) (d:=d),
      (1/2:ℝ)<F.toRulingFrame.chordDenominator (B.shear j)
        (K.curve a,K.curve (d+h)) := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  apply Filter.eventually_all.mpr
  intro j
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have dc : Continuous (fun h => F.toRulingFrame.chordDenominator (B.shear j)
      (K.curve a,K.curve (d+h))) := by
    unfold RulingFrame.chordDenominator RulingFrame.longitudinalStation
    fun_prop
  exact dc.continuousAt.eventually (Ioi_mem_nhds (by
    change (1/2:ℝ)<F.toRulingFrame.chordDenominator (B.shear j) (K.curve a,K.curve (d+0))
    rw [B.shortcutDenominator_zero]
    norm_num))

theorem face_model_eventually : ∀ᶠ h in 𝓝[≠] (0:ℝ),
    ∀ j : WallData.Site (K:=K) (a:=a) (d:=d),
      (B.data j).model.fraction h=B.faceFractions j h ∧
      (B.data j).model.second h=B.faceScreen j h := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  have marks : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ j : WallData.Site (K:=K) (a:=a) (d:=d),
      ∀ v, (B.data j).model.box (v.val,(B.data j).model.second h v)=
        edge (K.curve a) (K.curve (d+h)) ((B.data j).model.fraction h v) :=
    Filter.eventually_all.mpr (fun j => (B.data j).model.chord_eq)
  filter_upwards [B.denominator_eventually.filter_mono nhdsWithin_le_nhds,marks] with h den mark
  intro j
  exact F.toRulingFrame.fixedFaceScreen_unique (B.shear j) (F.x j.val) (B.data j).radius
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (B.data j).radius_pos.ne' (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
    (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero) (by norm_num : (0:ℝ)<1/2)
    (K.curve a,K.curve (d+h)) (den j) ((B.data j).model.fraction h)
    ((B.data j).model.second h) (by simpa only [(B.data j).chart] using! mark j)

private theorem source_parameter_of_open (short : U<L+1)
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) {s : ℝ} (hs : s∈Icc L U)
    (inside : K.curve s∈openCylinder (B.data j).model.box 0 1) :
    s∈Ioo ((B.data j).model.source 0) ((B.data j).model.source 1) := by
  obtain ⟨w,hw,eq⟩ := inside
  have solid : K.curve s∈F.solidBox (B.data j) :=
    ⟨w,⟨Ioo_subset_Icc_self hw.1,ball_subset_closedBall hw.2⟩,eq⟩
  obtain ⟨v,vs⟩ := B.source_witness short j hs solid
  have coordinates : (v.val,(B.data j).model.first v)=w :=
    (B.data j).model.box.injective (((B.data j).model.source_eq v).trans
      ((congrArg K.curve vs).trans eq.symm))
  have station : (v:ℝ)∈Ioo (0:ℝ) 1 := by
    have longitudinal : (v:ℝ)=w.1 := congrArg Prod.fst coordinates
    rw [longitudinal]
    exact hw.1
  rw [←vs]
  exact ⟨(B.exhaustive j).1 (show (0:Time)<v from station.1),
    (B.exhaustive j).1 (show v<(1:Time) from station.2)⟩

private theorem chord_fraction_of_open (h : ℝ)
    (den : ∀ j : WallData.Site (K:=K) (a:=a) (d:=d),
      (1/2:ℝ)<F.toRulingFrame.chordDenominator (B.shear j) (K.curve a,K.curve (d+h)))
    (mark : ∀ (j : WallData.Site (K:=K) (a:=a) (d:=d)) (v : Time),
      (B.data j).model.box (v.val,B.faceScreen j h v)=
        edge (K.curve a) (K.curve (d+h)) (B.faceFractions j h v))
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) {q : ℝ}
    (inside : edge (K.curve a) (K.curve (d+h)) q∈openCylinder (B.data j).model.box 0 1) :
    q∈Ioo (B.faceFractions j h 0) (B.faceFractions j h 1) := by
  obtain ⟨w,hw,eq⟩ := inside
  let v : Time := ⟨w.1,Ioo_subset_Icc_self hw.1⟩
  have tr : F.toRulingFrame.coord 0 (K.curve (d+h)-K.curve a)+
      B.shear j*F.toRulingFrame.coord 1 (K.curve (d+h)-K.curve a)≠0 := by
    rw [←F.toRulingFrame.chordDenominator_eq (B.shear j) (K.curve a,K.curve (d+h))]
    exact (lt_trans (by norm_num : (0:ℝ)<1/2) (den j)).ne'
  have injective : Function.Injective (fun q : ℝ =>
      ((B.data j).model.box.symm (edge (K.curve a) (K.curve (d+h)) q)).1) := by
    simpa only [(B.data j).chart,Homeomorph.symm_symm] using!
      F.toRulingFrame.comparisonChart_chord_station_injective
        (B.shear j) (F.x j.val) (B.data j).radius
        ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
        (B.data j).radius_pos.ne'
        (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
        (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero)
        (K.curve a) (K.curve (d+h)) tr
  have fraction : q=B.faceFractions j h v := by
    apply injective
    dsimp only
    rw [←eq,←mark j v,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rw [fraction]
  exact ⟨B.faceFractions_strictMono j h (show (0:Time)<v from hw.1.1),
    B.faceFractions_strictMono j h (show v<(1:Time) from hw.1.2)⟩

theorem movingExterior_outside (E : F.OrderedSites) (ab : a<d) (short : U<L+1)
    (lower : L≤a) (upper : d<U) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ (i : ExteriorIndex E) (u : Time)
      (j : WallData.Site (K:=K) (a:=a) (d:=d)),
        B.movingExterior E h i u∉openCylinder (B.data j).model.box 0 1 := by
  have endpoint : ∀ᶠ h in 𝓝 (0:ℝ), d+h<U :=
    (show ContinuousAt (fun h : ℝ => d+h) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using! upper)
  filter_upwards [B.eventually_source_holes E ab,B.eventually_return_holes E,
    B.denominator_eventually,B.faceScreen_mark_eventually,endpoint]
    with h source returned den marks last
  intro i u j
  rcases i with i|i
  · obtain ⟨ah,lo,width,hi,ordered⟩ := source
    have bounds := gap_bounds (B.sourceLeft E) (B.sourceRight E) ah lo width hi ordered i
    let s := (B.sourceIntervals E h i).1+(u:ℝ)*
      ((B.sourceIntervals E h i).2-(B.sourceIntervals E h i).1)
    have inside : s∈Icc (B.sourceIntervals E h i).1 (B.sourceIntervals E h i).2 :=
      affine_mem bounds.2.1 u
    have window : s∈Icc L U :=
      ⟨lower.trans (bounds.1.trans inside.1),inside.2.trans (bounds.2.2.trans last.le)⟩
    change K.curve s∉_
    intro hit
    have inHole := B.source_parameter_of_open short j window hit
    have avoid := gap_misses_hole (B.sourceLeft E) (B.sourceRight E) width ordered
      i (E.source.symm j) inside
    apply avoid
    change s∈Ioo ((B.data (E.source (E.source.symm j))).model.source 0)
      ((B.data (E.source (E.source.symm j))).model.source 1)
    rw [E.source.apply_symm_apply]
    exact inHole
  · obtain ⟨lo,width,hi,ordered⟩ := returned
    let left := fun k : Fin E.m => B.faceFractions (E.returned k) h 0
    let right := fun k : Fin E.m => B.faceFractions (E.returned k) h 1
    have bounds := gap_bounds left right zero_lt_one lo width hi ordered i
    let q := (B.movingReturnIntervals E h i).1+(u:ℝ)*
      ((B.movingReturnIntervals E h i).2-(B.movingReturnIntervals E h i).1)
    have inside : q∈Icc (B.movingReturnIntervals E h i).1 (B.movingReturnIntervals E h i).2 :=
      affine_mem bounds.2.1 u
    have same : B.movingExterior E h (Sum.inr i) u=edge (K.curve a) (K.curve (d+h)) q := by
      dsimp [movingExterior,q,lineEdge,edge]
      module
    rw [same]
    intro hit
    have inHole := B.chord_fraction_of_open h den marks j hit
    have avoid := gap_misses_hole left right width ordered i (E.returned.symm j) inside
    exact avoid (by simpa only [left,right,Equiv.apply_symm_apply] using! inHole)

end WallData.SimultaneousBoxes
end
end Trefoil.Nondevelopable
