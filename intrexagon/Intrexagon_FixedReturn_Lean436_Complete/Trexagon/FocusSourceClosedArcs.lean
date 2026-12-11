import TrexagonCompat
import FocusSourceGoodCuts

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology
open Trefoil.OneHole.Extraction

noncomputable section
set_option maxHeartbeats 1000000

noncomputable def sourceEarlierCanonicalClosure (K : AnalyticKnot) (focus a h κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) : Set Space :=
  range (sourceReturnedReference K focus a (-h) κ nz R rn) ∪
    (K.curve '' Icc a (focus-2*h) ∪
      edge (K.curve a) (K.curve (focus-h)) '' Icc 0 κ)

noncomputable def sourceLaterCanonicalClosure (K : AnalyticKnot) (focus d h κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) : Set Space :=
  range (sourceReturnedReference K focus d h κ nz R rn) ∪
    (K.curve '' Icc (focus+2*h) d ∪
      edge (K.curve d) (K.curve (focus+h)) '' Icc 0 κ)

private theorem monotone_height_exterior_product {z : ℝ → ℝ} {e ρ lo hi q : ℝ}
    (unit : e=1 ∨ e= -1) (mono : MonotoneOn (fun s => e*z s) (Icc (-ρ) ρ))
    (il : lo∈Icc (-ρ) ρ) (ih : hi∈Icc (-ρ) ρ) (iq : q∈Icc (-ρ) ρ)
    (ordered : lo≤hi) (outside : q≤lo ∨ hi≤q) :
    0≤(z q-z lo)*(z q-z hi) := by
  have oriented : 0≤(e*z q-e*z lo)*(e*z q-e*z hi) := by
    rcases outside with before|after
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono iq il before))
        (sub_nonpos.mpr (mono iq ih (before.trans ordered)))
    · exact mul_nonneg (sub_nonneg.mpr (mono il iq (ordered.trans after)))
        (sub_nonneg.mpr (mono ih iq after))
  have equality : (e*z q-e*z lo)*(e*z q-e*z hi)=(z q-z lo)*(z q-z hi) := by
    rcases unit with rfl|rfl <;> ring
  rwa [equality] at oriented

private theorem image_of_fixed {f : Space → Space} {S : Set Space}
    (fixed : ∀ x∈S, f x=x) : f '' S=S := by
  calc f '' S = id '' S := image_congr fixed
       _ = S := image_id _

theorem original_source_closed_arcs_to_canonical_returns
    (K : AnalyticKnot) (focus : ℝ) (nz : torsionNumerator K focus≠0)
    {a b ca cb ε : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (caNeg : ca<0) (cbPos : 0<cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve b)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve b)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) b)≠0)
    (af : a<focus) (fb : focus<b) (short : b<a+1) (ep : 0<ε)
    {T : Set Space} (compactT : IsCompact T) (missT : K.curve focus∉T) :
    ∃ (R : ℝ) (rp : 0<R), ∃ r>(0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ d : ℝ, |d-b|<ε ∧ ∃ k : Time, ∃ w∈Ioo (0:ℝ) 1,
        (k:ℝ)∈Ioo (0:ℝ) 1 ∧
        (a<focus-2*h ∧ focus+2*h<d ∧ d<a+1) ∧
        edge (K.curve (focus-h)) (K.curve (focus+h)) k=
          edge (K.curve a) (K.curve d) w ∧
        LinearIndependent ℝ ![deriv K.curve d,K.curve (focus+h)-K.curve (focus-h),
          K.curve d-K.curve a] ∧
        (∃ᶠ p : Marks in 𝓝 ((a,focus-h),(focus+h,d)),
          ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧
        ∃ κn∈Ico (1/3:ℝ) 1, ∃ κp∈Ico (1/3:ℝ) 1,
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ t x, x∈T → J t x=x) ∧
            (∀ t x, 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖ → J t x=x) ∧
            (∀ t q, q∈Icc a (focus-2*h) ∪ Icc (focus+2*h) d → J t (K.curve q)=K.curve q) ∧
            (∀ t v, v∈Icc (0:ℝ) κn →
              J t (edge (K.curve a) (K.curve (focus-h)) v)=
                edge (K.curve a) (K.curve (focus-h)) v) ∧
            (∀ t v, v∈Icc (0:ℝ) κp →
              J t (edge (K.curve d) (K.curve (focus+h)) v)=
                edge (K.curve d) (K.curve (focus+h)) v) ∧
            (∀ t,
              J t (sourceReturnedArc K focus a (-h) κn 0)=sourceReturnedArc K focus a (-h) κn 0 ∧
              J t (sourceReturnedArc K focus a (-h) κn 1)=sourceReturnedArc K focus a (-h) κn 1 ∧
              J t (sourceReturnedArc K focus d h κp 0)=sourceReturnedArc K focus d h κp 0 ∧
              J t (sourceReturnedArc K focus d h κp 1)=sourceReturnedArc K focus d h κp 1) ∧
            J 1 '' OneHole.closedArc K a (focus-h)=
              sourceEarlierCanonicalClosure K focus a h κn nz R rp.ne' ∧
            J 1 '' OneHole.closedArc K (focus+h) d=
              sourceLaterCanonicalClosure K focus d h κp nz R rp.ne' := by
  let z := sourceCoordinate K focus nz 2
  obtain ⟨e,ρ,unit,ρpos,monotonicity⟩ := cubic_regularization_strictMono
    (sourceCoordinate_analytic K focus nz 2 0) (sourceCoordinate_orders K focus nz).2.2
  have mono : MonotoneOn (fun s => e*z s) (Icc (-ρ) ρ) := by
    simpa only [zero_mul,add_zero] using! (monotonicity 0 le_rfl).monotoneOn
  let σ := (a+1-b)/2
  have σpos : 0<σ := by dsimp [σ]; linarith
  have upper : b+σ<a+1 := by dsimp [σ]; linarith
  let U : Set ℝ := Icc a (b+σ) \ Ioo (focus-ρ) (focus+ρ)
  let S : Set Space := K.curve '' U ∪ T
  have compact : IsCompact S :=
    ((isCompact_Icc.diff isOpen_Ioo).image (K.analytic.contDiff (n:=1)).continuous).union compactT
  have miss : K.curve focus∉S := by
    rintro (⟨q,hq,equal⟩|inT)
    · have nq : q≠focus := by
        intro eq
        subst q
        exact hq.2 (show focus∈Ioo (focus-ρ) (focus+ρ) by constructor <;> linarith)
      rcases lt_or_gt_of_ne nq with before|after
      · exact (curve_distinct_short K before (by linarith [hq.1.1,fb,short])).symm equal
      · exact (curve_distinct_short K after (by linarith [hq.1.2,af])) equal
    · exact missT inT
  let tolerance := min ε (min σ ((b-focus)/4))
  have tolerancePos : 0<tolerance := lt_min ep (lt_min σpos (by linarith))
  obtain ⟨R,rp,r₀,r₀pos,all⟩ :=
    original_source_cut_good_approximations_and_returned_motion_with_chord_exterior
      K focus nz left right caNeg cbPos outerLateral outerTangent outerCurvature
        af fb short tolerancePos compact miss
  let r := min r₀ (min (ρ/3) (min ((focus-a)/3) ((b-focus)/4)))
  have rpos : 0<r := lt_min r₀pos (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  refine ⟨R,rp,r,rpos,?_⟩
  intro h hh
  have hc : h<r₀ := hh.2.trans_le (min_le_left ..)
  have hρ : h<ρ/3 := hh.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have ha : h<(focus-a)/3 := hh.2.trans_le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hb : h<(b-focus)/4 := hh.2.trans_le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨d,close,k,w,wi,ki,order,crossing,ind,approx,κn,kn,κp,kp,J,
    cf,ci,initial,remote,radial,prefixN,prefixP,height,ends,imageN,imageP⟩ := all h ⟨hh.1,hc⟩
  have nearε : |d-b|<ε := close.trans_le (min_le_left ..)
  have nearσ : |d-b|<σ := close.trans_le ((min_le_right ..).trans (min_le_left ..))
  have nearB : |d-b|<(b-focus)/4 := close.trans_le ((min_le_right ..).trans (min_le_right ..))
  have dmax : d<b+σ := by linarith [(abs_lt.mp nearσ).2]
  have earlyBound : a<focus-2*h := by linarith
  have lateBound : focus+2*h<d := by linarith [(abs_lt.mp nearB).1]
  have il : 2*(-h)∈Icc (-ρ) ρ := by constructor <;> linarith [hh.1]
  have ih : 2*h∈Icc (-ρ) ρ := by constructor <;> linarith [hh.1]
  have retained (t : Time) (q : ℝ)
      (hq : q∈Icc a (focus-2*h) ∪ Icc (focus+2*h) d) : J t (K.curve q)=K.curve q := by
    by_cases inside : q∈Ioo (focus-ρ) (focus+ρ)
    · apply height
      have iq : q-focus∈Icc (-ρ) ρ := by constructor <;> linarith [inside.1,inside.2]
      have outside : q-focus≤2*(-h) ∨ 2*h≤q-focus := by
        rcases hq with early|late
        · exact Or.inl (by linarith [early.2])
        · exact Or.inr (by linarith [late.1])
      have product := monotone_height_exterior_product unit mono il ih iq (by linarith [hh.1]) outside
      simpa only [z,sourceCoordinate,focalHeight,add_sub_cancel,add_sub_cancel_left,
        add_sub_cancel_right] using product
    · apply remote t (K.curve q)
      apply Or.inl
      refine ⟨q,⟨?_,inside⟩,rfl⟩
      rcases hq with early|late
      · exact ⟨early.1,by linarith [early.2,fb,σpos,hh.1]⟩
      · exact ⟨by linarith [late.1,af,hh.1],late.2.trans dmax.le⟩
  have fixedEarly : J 1 '' (K.curve '' Icc a (focus-2*h))=K.curve '' Icc a (focus-2*h) :=
    image_of_fixed (by rintro _ ⟨q,hq,rfl⟩; exact retained 1 q (Or.inl hq))
  have fixedLate : J 1 '' (K.curve '' Icc (focus+2*h) d)=K.curve '' Icc (focus+2*h) d :=
    image_of_fixed (by rintro _ ⟨q,hq,rfl⟩; exact retained 1 q (Or.inr hq))
  have fixedChordN : J 1 '' (edge (K.curve a) (K.curve (focus-h)) '' Icc 0 κn)=
      edge (K.curve a) (K.curve (focus-h)) '' Icc 0 κn :=
    image_of_fixed (by rintro _ ⟨v,hv,rfl⟩; exact prefixN 1 v hv)
  have fixedChordP : J 1 '' (edge (K.curve d) (K.curve (focus+h)) '' Icc 0 κp)=
      edge (K.curve d) (K.curve (focus+h)) '' Icc 0 κp :=
    image_of_fixed (by rintro _ ⟨v,hv,rfl⟩; exact prefixP 1 v hv)
  have factorN := closedArc_earlier_factorization K focus a (neg_nonpos.mpr hh.1.le)
    (show a≤focus+2*(-h) by linarith) (show κn∈Icc (0:ℝ) 1 from ⟨by linarith [kn.1],kn.2.le⟩)
  have factorP := closedArc_later_factorization K focus d hh.1.le lateBound.le
    (show κp∈Icc (0:ℝ) 1 from ⟨by linarith [kp.1],kp.2.le⟩)
  refine ⟨d,nearε,k,w,wi,ki,⟨earlyBound,lateBound,order.2.2.2⟩,crossing,ind,approx,
    κn,kn,κp,kp,J,cf,ci,initial,(fun t x hx => remote t x (Or.inr hx)),radial,
      retained,prefixN,prefixP,ends,?_,?_⟩
  · change J 1 '' OneHole.closedArc K a (focus-h)=_
    have normalize : focus+2*(-h)=focus-2*h := by ring
    have first : focus+(-h)=focus-h := by ring
    rw [first,normalize] at factorN
    rw [factorN,image_union,image_union,imageN,fixedEarly,fixedChordN]
    rfl
  · rw [factorP,image_union,image_union,imageP,fixedLate,fixedChordP]
    rfl

end
end Trefoil.MovingFocus
