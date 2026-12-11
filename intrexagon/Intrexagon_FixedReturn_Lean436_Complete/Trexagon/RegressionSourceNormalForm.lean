import TrexagonCompat
import RegressionLateralJets
import SourceLateralGerms
import FocusCasesSampling

namespace Trefoil.OneHole.Extraction.RegressionHit
open Set Filter Cone
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {K : AnalyticKnot} {a t : ℝ} {R : FullLineTracking K a t}

noncomputable def sourceFrame (G : RegressionHit R) : Space ≃ᵃ[ℝ] Space :=
  focalNormalFrame G.frame.frame (K.curve a)

noncomputable def normalKnot (G : RegressionHit R) : AnalyticKnot := affineKnot K G.sourceFrame

theorem anchor_on_tangent (G : RegressionHit R) :
    K.curve a=K.curve G.u+G.c a • deriv K.curve G.u := by
  simpa only [G.branch.source] using! G.tangentLine.self_of_nhds

theorem translated_frame (G : RegressionHit R) (s : ℝ) :
    G.frame.frame (K.curve s-K.curve a)=
      G.frame.frame (K.curve s-K.curve G.u)-G.c a • ![1,0,0] := by
  rw [G.anchor_on_tangent]
  have difference : K.curve s-(K.curve G.u+G.c a • deriv K.curve G.u)=
      (K.curve s-K.curve G.u)-G.c a • deriv K.curve G.u := by abel
  rw [difference,map_sub,map_smul,G.frame.tangent]

theorem focal_source_germ (G : RegressionHit R) :
    Nonempty (FocusCases.FocalHit G.normalKnot G.u (-G.c a)) := by
  obtain ⟨ay,oy⟩ := G.frame.orders 1
  obtain ⟨az,oz⟩ := G.frame.orders 2
  have yorder : ay.order=2 := by simpa using! oy
  have zorder : az.order=3 := by simpa using! oz
  obtain ⟨v,av,_,ygerm⟩ := ay.order_eq_nat_iff.mp yorder
  obtain ⟨h,ah,hn,zgerm⟩ := az.order_eq_nat_iff.mp zorder
  have shift : Tendsto (fun s : ℝ => G.u+s) (𝓝 0) (𝓝 G.u) := by
    simpa using! (continuous_const.add continuous_id).tendsto (0:ℝ)
  have framePoint (s : ℝ) : G.normalKnot.curve s=
      !₂[G.frame.frame (K.curve s-K.curve G.u) 0-G.c a,
        G.frame.frame (K.curve s-K.curve G.u) 1,
        -2*G.frame.frame (K.curve s-K.curve G.u) 2] := by
    change focalNormalFrame G.frame.frame (K.curve a) (K.curve s)=_
    rw [focalNormalFrame_apply,G.translated_frame]
    ext j
    fin_cases j <;> simp [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  refine ⟨⟨?_,fun s => v (G.u+s),fun s => -2*h (G.u+s),
    av.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero G.u),
    (continuousAt_const.mul (ah.continuousAt.comp_of_eq
      (continuousAt_const.add continuousAt_id) (add_zero G.u))),
    by simpa using! mul_ne_zero (by norm_num : (-2:ℝ)≠0) hn,?_⟩⟩
  · rw [framePoint]
    simp
  · filter_upwards [shift.eventually ygerm,shift.eventually zgerm] with s ys zs
    rw [framePoint]
    have yy : G.frame.frame (K.curve (G.u+s)-K.curve G.u) 1=s^2*v (G.u+s) := by
      simpa only [smul_eq_mul,add_sub_cancel_left] using! ys
    have zz : G.frame.frame (K.curve (G.u+s)-K.curve G.u) 2=s^3*h (G.u+s) := by
      simpa only [smul_eq_mul,add_sub_cancel_left] using! zs
    constructor
    · exact yy
    · change -2*G.frame.frame (K.curve (G.u+s)-K.curve G.u) 2=s^3*(-2*h (G.u+s))
      rw [zz]
      ring

theorem anchor_source_germ (G : RegressionHit R) :
    Nonempty (LateralHit G.normalKnot a 0 (-G.c a)) := by
  obtain ⟨transverse,normal,curve⟩ := tangent_family_lateral_jets K G.frame
    (f:=id) analyticAt_id G.branch.ag G.analytic rfl G.branch.source G.tangentLine
    (by simp) G.moving G.nonzero
  apply lateralHit_in_focal_frame K G.frame.frame (K.curve a) a 0 (-G.c a)
  · ext j
    fin_cases j <;> simp [Matrix.cons_val_two]
  · simpa using! G.nonzero
  · exact transverse
  · exact normal
  · simpa using! curve

theorem tracked_source_germ {u z : ℝ}
    (G : RegressionHit R) (P : TrackedHit R u z)
    (nonfocal : ¬FocalCoordinate K R.endpoint a z) (different : z≠G.z) :
    Nonempty (LateralHit G.normalKnot u (-G.c a*z/G.z) (-G.c a)) := by
  obtain ⟨c,ac,ca,inc⟩ := G.tracked_tangent_family P
  have point := inc.self_of_nhds
  rw [P.source,G.branch.source] at point
  have cnot : c a≠0 := by
    rw [ca]
    apply mul_ne_zero G.nonzero
    intro zero
    exact different ((div_eq_one_iff_eq G.offAnchor).mp (by linarith))
  have distance : -G.c a*z/G.z-(-G.c a)=c a := by
    rw [ca]
    ring
  obtain ⟨transverse,normal,curve⟩ := G.tracked_lateral_jets P nonfocal different
  apply lateralHit_in_focal_frame K G.frame.frame (K.curve a) u
    (-G.c a*z/G.z) (-G.c a)
  · rw [G.translated_frame,point]
    have delta : K.curve G.u+c a • deriv K.curve G.u-K.curve G.u=c a • deriv K.curve G.u := by abel
    rw [delta,map_smul,G.frame.tangent]
    ext j
    fin_cases j
    · norm_num [Pi.sub_apply,Pi.smul_apply]
      simp only [neg_mul] at distance
      linarith only [distance]
    · simp
    · simp [Matrix.cons_val_two]
  · rwa [distance]
  · exact transverse
  · exact normal
  · rw [distance,ca]
    exact curve

theorem classified_source_germs (D : ContactRuling K a t)
    (G : RegressionHit D.tracking) :
    Nonempty (FocusCases.FocalHit G.normalKnot G.u (-G.c a)) ∧
    Nonempty (LateralHit G.normalKnot a 0 (-G.c a)) ∧
    ∀ u z : ℝ, K.curve u=edge (K.curve a) (K.curve t) z → z≠G.z →
      Nonempty (LateralHit G.normalKnot u (-G.c a*z/G.z) (-G.c a)) := by
  refine ⟨G.focal_source_germ,G.anchor_source_germ,?_⟩
  intro u z hit different
  obtain ⟨P⟩ := D.tracking.hit hit
  apply G.tracked_source_germ P _ different
  intro focal
  exact different (D.tracking.unique_focus D.anchor z G.z focal G.focal)

end
end Trefoil.OneHole.Extraction.RegressionHit
