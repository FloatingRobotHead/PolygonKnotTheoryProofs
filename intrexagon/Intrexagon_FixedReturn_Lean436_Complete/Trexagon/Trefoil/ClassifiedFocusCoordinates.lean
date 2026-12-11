import TrexagonCompat
import RegressionEndpointGeometry
import Trefoil.AdverseBandAvoidance
import Trefoil.ClassifiedPhysicalCube

namespace Trefoil.OneHole.Extraction.RegressionHit
open Set Filter Cone FocusCases
open scoped Topology RealInnerProductSpace
noncomputable section

variable {K : AnalyticKnot} {a t : ℝ} {R : FullLineTracking K a t}

noncomputable def chordFrame (G : RegressionHit R) : Space ≃ᵃ[ℝ] Space :=
  G.sourceFrame.trans (longitudinalFrame (-G.c a / G.z) (div_ne_zero (neg_ne_zero.mpr G.nonzero) G.offAnchor))

theorem chordFrame_edge (G : RegressionHit R) (q : ℝ) :
    G.chordFrame (edge (K.curve a) (K.curve t) q)=toSpace (q,0,0) := by
  change longitudinalFrame (-G.c a/G.z) (div_ne_zero (neg_ne_zero.mpr G.nonzero) G.offAnchor) (G.sourceFrame _)=_
  rw [G.normal_return_point,longitudinalFrame_axis]
  have h : (-G.c a*q/G.z)/(-G.c a/G.z)=q := by field_simp [G.nonzero,G.offAnchor] <;> ring
  rw [h]

theorem chordFrame_germs (D : ContactRuling K a t) (G : RegressionHit D.tracking) :
    let J := affineKnot K G.chordFrame
    Nonempty (FocalHit J G.u G.z) ∧ Nonempty (LateralHit J a 0 G.z) ∧
      ∀ s x, J.curve s=toSpace (x,0,0) → x≠G.z → Nonempty (LateralHit J s x G.z) := by
  let v := -G.c a / G.z
  have vn : v≠0 := div_ne_zero (neg_ne_zero.mpr G.nonzero) G.offAnchor
  have ratio : -G.c a/v=G.z := by dsimp [v]; field_simp [G.nonzero,G.offAnchor]
  let J := affineKnot G.normalKnot (longitudinalFrame v vn)
  have eq : J=affineKnot K G.chordFrame := affineKnot_trans ..
  change Nonempty (FocalHit _ _ _) ∧ _
  rw [←eq]
  obtain ⟨H⟩ := G.focal_source_germ
  obtain ⟨A⟩ := G.anchor_source_germ
  refine ⟨⟨by simpa only [ratio] using! H.longitudinal_normalized v vn⟩,
    ⟨by simpa only [zero_div,ratio] using! A.longitudinal_normalized v vn⟩,?_⟩
  intro s x point off
  have prev : G.normalKnot.curve s=toSpace (v*x,0,0) := by
    apply (longitudinalFrame v vn).injective
    rw [longitudinalFrame_axis,mul_div_cancel_left₀ _ vn]
    exact point
  have different : v*x≠ -G.c a := by
    intro h; exact off (by rw [←ratio,←h,mul_div_cancel_left₀ _ vn])
  obtain ⟨L⟩ := G.axis_source_germ D prev different
  exact ⟨by simpa only [mul_div_cancel_left₀ _ vn,ratio] using! L.longitudinal_normalized v vn⟩

theorem positive_fraction (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (ex : Exposed K a) : 0<G.z := by
  obtain ⟨n,_,support⟩ := ex
  have d : K.curve G.u - K.curve a=G.z • (K.curve t-K.curve a) := by rw [G.onLine]; unfold edge; module
  have ne : K.curve G.u ≠ K.curve a := by
    intro e
    exact (smul_ne_zero G.offAnchor (sub_ne_zero.mpr D.distinct)) (d.symm.trans (sub_eq_zero.mpr e))
  have hu := support G.u ne
  have ht := support t D.distinct
  have val := congrArg (fun y : Space => ⟪n,y⟫) d
  simp only [inner_sub_right,real_inner_smul_right] at val
  by_contra! nonpos
  have := mul_nonneg_of_nonpos_of_nonpos nonpos (sub_nonpos.mpr ht.le)
  linarith

theorem terminal_iff_fraction_one (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (turn : t∈Ioo a (a+1)) : G.u=t ↔ G.z=1 := by
  constructor
  · intro eq
    have d : (G.z-1) • (K.curve t-K.curve a)=0 := by
      have h := G.onLine
      rw [eq] at h
      calc _ = edge (K.curve a) (K.curve t) G.z-K.curve t := by unfold edge; module
           _ = 0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_right (sub_ne_zero.mpr D.distinct))
  · intro eq
    have h : K.curve G.u=K.curve t := by simpa [eq,edge] using! G.onLine
    rcases lt_trichotomy G.u t with l|same|r
    · exact False.elim (curve_distinct_short K l (by linarith [G.inTurn.1,turn.2]) h.symm)
    · exact same
    · exact False.elim (curve_distinct_short K r (by linarith [G.inTurn.2,turn.1]) h)

theorem selected_adverse_split (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (selected : Chunk9.Selected K a t G.u)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    (H : FocalHit (affineKnot K G.chordFrame) G.u G.z) (adverse : H.vertical 0<0) :
    ∀ ρ>0, ∃ (E : OneHole.Event K) (C : Tangle.MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t G.u ρ E ∧ C.i=G.u ∧
      SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨x,hx,hit⟩ := selected.active.2
  have coord : x=G.z := by
    have h := congrArg G.chordFrame (hit.symm.trans G.onLine)
    rw [G.chordFrame_edge,G.chordFrame_edge] at h
    exact congrArg (fun v : Space => v 0) h
  have inner : G.z∈Ioo (0:ℝ) 1 := coord ▸ hx
  obtain ⟨_,⟨A⟩,all⟩ := G.chordFrame_germs D
  have term : (affineKnot K G.chordFrame).curve t=toSpace (1,0,0) := by
    simpa [edge] using! G.chordFrame_edge 1
  obtain ⟨T⟩ := all t 1 term inner.2.ne'
  let data : FocalInteriorGeometry (affineKnot K G.chordFrame) a t G.u :=
    ⟨1,G.z,inner,selected.active.1,A,T,H,adverse,fun s x _ _ ne pt => all s x pt ne⟩
  exact data.selected_focus_has_split_smoothing knotted noHex selected

end
end Trefoil.OneHole.Extraction.RegressionHit
