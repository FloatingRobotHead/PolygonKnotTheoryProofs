import TrexagonCompat
import Trefoil.SpectatorReturnSection
import Trefoil.SingleOrdinaryCrossing
import Mathlib.Analysis.Calculus.DSlope

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section
open private cyclic_volume volume_self plane_of_meeting from Trefoil.SingleOrdinaryCrossing

noncomputable def spectatorSideProduct (A B J P Q : Space) : ℝ :=
  let N := binormalForm (B-A) (Q-P)
  N (J-A) * N (P-A)

private theorem clear_of_side_product {f : ℝ → Space} {l j r : ℝ} (lj : l<j) (jr : j<r)
    {A B : Space} (F : Space →L[ℝ] ℝ) (flat : F B=F A) (marked : F (f j)=F A)
    (mono : StrictMonoOn (F ∘ f) (Icc l r))
    (sign : 0<spectatorSideProduct A B (f j) (f l) (f r)) :
    Disjoint (Cap.graphChordTrack f F l r) (edge A B '' Icc 0 1) := by
  apply track_clear_of_same_side f F (lj.trans jr) mono A B flat
  intro u hu level
  obtain rfl : u=j := mono.injOn hu ⟨lj.le,jr.le⟩ (level.trans marked.symm)
  let N := binormalForm (B-A) (f r-f l)
  have base : N B=N A := sub_eq_zero.mp ((N.map_sub ..).symm.trans (volume_self ..).1)
  have sec : N (f r)=N (f l) := sub_eq_zero.mp ((N.map_sub ..).symm.trans (volume_self ..).2)
  have obs : N (secantAtHeight f F l r u)=N (f l) := by
    simp only [secantAtHeight,edge,map_add,map_smul,smul_eq_mul,sec]; ring
  change 0<N (f u-A)*N (f l-A) at sign
  simp only [map_sub] at sign
  rcases mul_pos_iff.mp sign with pos|neg
  · exact ⟨N,base,sub_pos.mp pos.1,obs ▸ sub_pos.mp pos.2⟩
  · exact ⟨-N,congrArg Neg.neg base,neg_lt_neg (sub_neg.mp neg.1),
      neg_lt_neg (show N (secantAtHeight f F l r u) < N A by rw [obs]; exact sub_neg.mp neg.2)⟩

private noncomputable def returnPlane (K : AnalyticKnot) (a t b : ℝ) :=
  binormalForm (K.curve t-K.curve a) (dslope K.curve t b)

private theorem returnPlane_cont (K : AnalyticKnot) (a t : ℝ) :
    ContinuousAt (returnPlane K a t) t := by
  have d : ContinuousAt (dslope K.curve t) t := continuousAt_dslope_same.mpr (K.analytic t trivial).differentiableAt
  have coord (i : Fin 3) : ContinuousAt (fun b => dslope K.curve t b i) t :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousAt.comp d
  unfold returnPlane binormalForm
  exact (((continuousAt_const.mul (coord 2)).sub (continuousAt_const.mul (coord 1))).smul continuousAt_const
    |>.add (((continuousAt_const.mul (coord 0)).sub (continuousAt_const.mul (coord 2))).smul continuousAt_const)).add
    (((continuousAt_const.mul (coord 1)).sub (continuousAt_const.mul (coord 0))).smul continuousAt_const)

private theorem returnPlane_levels (K : AnalyticKnot) {a t j z : ℝ}
    (hit : K.curve j=edge (K.curve a) (K.curve t) z) (b : ℝ) :
    let H := returnPlane K a t b
    H (K.curve b)=H (K.curve a) ∧ H (K.curve j)=H (K.curve a) := by
  let H := returnPlane K a t b
  have dt : H (K.curve t-K.curve a)=0 := (volume_self ..).1
  have slope : H (dslope K.curve t b)=0 := (volume_self ..).2
  have db : H (K.curve b-K.curve t)=0 := by rw [←sub_smul_dslope,map_smul,slope,smul_zero]
  have mark : K.curve j-K.curve a=z • (K.curve t-K.curve a) := by rw [hit]; unfold edge; module
  refine ⟨(sub_eq_zero.mp ((H.map_sub ..).symm.trans db)).trans (sub_eq_zero.mp ((H.map_sub ..).symm.trans dt)),?_⟩
  apply sub_eq_zero.mp
  change H (K.curve j)-H (K.curve a)=0
  rw [←map_sub,mark,map_smul,dt,smul_zero]

theorem nondevelopable_marked_cut_of_side_products (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1)
    (R : FullLineTracking K a t) (rank : rulingDet K R.endpoint a≠0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E,
      (∀ j∈E.D.sites.erase C.i, 0<spectatorSideProduct (K.curve E.a) (K.curve E.b) (K.curve j)
        (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2)) →
      ConnectorClearance C E.b → ∀ᶠ s in 𝓝 E.b, ConnectorClearance C s →
        MarkedPrivateRealization C s ρ := by
  let H := returnPlane K a t
  let F (b j : ℝ) := H t (deriv K.curve j) • H b
  have inc (j) (hj : j∈physicalSites K a t) : 0<F t j (deriv K.curve j) := by
    obtain ⟨z,hz,hit⟩ := hj.2
    obtain ⟨P⟩ := R.hit hit
    have ord := P.ordinary_of_nondevelopable hz.1.ne' hz.2.ne rank
    have off : K.curve j-K.curve a=z • (K.curve t-K.curve a) := by rw [hit]; unfold edge; module
    have nz : H t (deriv K.curve j)≠0 := by
      intro zero
      change binormalForm (K.curve t-K.curve a) (dslope K.curve t t) (deriv K.curve j)=0 at zero
      rw [dslope_same] at zero
      apply ord
      rw [cyclic_volume,cyclic_volume,off,map_smul,smul_eq_mul]
      have swap (x y w : Space) : binormalForm y w x = -(binormalForm x w y) := by
        unfold binormalForm; simp; ring
      rw [swap,zero,neg_zero,mul_zero]
    exact mul_self_pos.mpr nz
  have c (j : ℝ) : ContinuousAt (fun b => F b j) t :=
    (continuousAt_const (y := H t (deriv K.curve j))).smul (returnPlane_cont K a t)
  filter_upwards [source_cut_of_moving_return_heights K knotted turn F (fun j _ => c j) inc] with ρ ready
  obtain ⟨ε,ep,build⟩ := ready
  refine ⟨ε,ep,?_⟩
  intro i E loc fan
  obtain ⟨C,realize⟩ := build i E loc fan
  refine ⟨C,fun products => realize ?_⟩
  intro j hj mono
  have mem := Finset.mem_of_mem_erase hj
  obtain ⟨z,_,hit⟩ := ((loc.sites j).mp mem).2
  have levels := returnPlane_levels K hit E.b
  have ord := E.D.order j mem
  apply clear_of_side_product ord.2.1 ord.2.2.1 (F E.b j) _ _ mono (products j hj)
  · rw [loc.anchor]; exact congrArg (fun x : ℝ => H t (deriv K.curve j)*x) levels.1
  · rw [loc.anchor]; exact congrArg (fun x : ℝ => H t (deriv K.curve j)*x) levels.2

end
end Trefoil.OneHole.Extraction
