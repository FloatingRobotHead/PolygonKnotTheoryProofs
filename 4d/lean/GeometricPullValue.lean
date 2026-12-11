import PullCornerHeights
import PullSignRule
import SmoothChordPull
namespace KnotRemanence.Oriented.PullValue
open Set Topology
open GPVPositionedWord GPVPositionedWord.BackwardSplit GPVPositionedWord.ChordSplit BackwardValue
open scoped ContDiff
noncomputable section
attribute [local irreducible] SmoothPull.motion

def spatialFrame (F : ProjectionPlane ≃ₜ ProjectionPlane) : PullSpace ≃ₜ PullSpace where
  toFun p := pullPoint (F (p 0,p 1)).1 (F (p 0,p 1)).2 (p 2)
  invFun p := pullPoint (F.symm (p 0,p 1)).1 (F.symm (p 0,p 1)).2 (p 2)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := by apply continuous_pi; intro i; fin_cases i <;> fun_prop
  continuous_invFun := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

private def conjugate (F : PullSpace ≃ₜ PullSpace) (H : AmbientIsotopy PullSpace) :
    AmbientIsotopy PullSpace where
  homeomorph t := (F.trans (H.homeomorph t)).trans F.symm
  continuous := F.symm.continuous.comp (H.continuous.comp
    (continuous_fst.prodMk (F.continuous.comp continuous_snd)))
  continuous_symm := F.symm.continuous.comp (H.continuous_symm.comp
    (continuous_fst.prodMk (F.continuous.comp continuous_snd)))
  start := by ext p; simp [H.start]

/-- A single support box on two shadows. Heights may vary through the
entire interval between the listed endpoint profiles. The two stationary
branches can straddle each other at a resolved double point. -/
structure Placement {n m : ℕ} (S : OneHole.PeriodicShadow n) (T : OneHole.PeriodicShadow m)
    (h : Bool → ℝ → ℝ) where
  frame : ProjectionPlane ≃ₜ ProjectionPlane
  z : ℝ
  pieces : ∀ t,
    (∃ y, frame (S.curve t) = pullProjection (SmoothPull.strand z 0 y) ∧
      frame (T.curve t) = pullProjection (SmoothPull.strand z 1 y) ∧ ∀ b, h b t = z) ∨
    (S.curve t = T.curve t ∧
      (2 ≤ |(frame (S.curve t)).1| ∨ 1 ≤ |(frame (S.curve t)).2| ∨
      (∀ b, h b t ≤ z-1) ∨ (∀ b, z+1 ≤ h b t)))

private theorem mixt_bounds (x a b : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    min a b ≤ (1-x)*a+x*b ∧ (1-x)*a+x*b ≤ max a b := by
  cases le_total a b with
  | inl h =>
    rw [min_eq_left h,max_eq_right h]
    constructor <;> nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h)]
  | inr h =>
    rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h)]

theorem Placement.transport {n m : ℕ} {S : OneHole.PeriodicShadow n} {T : OneHole.PeriodicShadow m}
    {h : Bool → ℝ → ℝ} (P : Placement S T h) (E : Sites) :
    ∃ H : AmbientIsotopy PullSpace, ∀ (p : ℕ → Bool) t,
      H.homeomorph 1 (xyz S (E.mix h p) t) = xyz T (E.mix h p) t := by
  let F := spatialFrame P.frame
  refine ⟨conjugate F (SmoothPull.motion P.z),fun p t => ?_⟩
  apply F.injective
  change F (F.symm ((SmoothPull.motion P.z).homeomorph 1 (F (xyz S (E.mix h p) t)))) = F (xyz T (E.mix h p) t)
  rw [F.apply_symm_apply]
  have frame (U : ProjectionPlane) (b : ℝ) : F (pullPoint U.1 U.2 b) =
      pullPoint (P.frame U).1 (P.frame U).2 b := rfl
  unfold xyz
  rw [frame,frame]
  rcases P.pieces t with ⟨y,hs,ht,hz⟩ | ⟨eq,out⟩
  · have he : E.mix h p t = P.z := by simp only [Sites.mix,hz]; ring
    rw [hs,ht,he]
    exact SmoothPull.moves_strand P.z 1 y
  · rw [←eq]
    apply SmoothPull.fixes_outside
    change 2 ≤ |(P.frame (S.curve t)).1| ∨ 1 ≤ |(P.frame (S.curve t)).2| ∨ 1 ≤ |E.mix h p t - P.z|
    apply out.imp_right
    apply Or.imp_right
    have bounds := mixt_bounds (E.α p t) (h false t) (h true t) (switch_bounds _)
    change min _ _ ≤ E.mix h p t ∧ E.mix h p t ≤ max _ _ at bounds
    rintro (below|above)
    · have hb := bounds.2.trans (max_le (below false) (below true))
      exact (le_abs_self (-(E.mix h p t-P.z))).trans_eq (abs_neg _) |>.trans' (by linarith)
    · have hb := (le_min (above false) (above true)).trans bounds.1
      exact (le_abs_self _).trans' (by linarith)

def value {G : Type*} [AddCommGroup G] {n : ℕ} (v : Curve → G) (W : GPVPositionedWord)
    (sg : ℕ → Bool) (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n) : G :=
  wordValue W ((extended (fun J => v J-v unknot)) ∘ closeOnShadow S L) W sg

/-- A local geometric certificate only uses two reference heights and visit
and support data. All intervening resolutions and the single ambient motion
are constructed in the proof. -/
structure PullChart {n m : ℕ} (W V : GPVPositionedWord) (sg tg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (T : OneHole.PeriodicShadow m)
    (L : W.ActiveLabel ≃ Fin n) (M : V.ActiveLabel ≃ Fin m) where
  sites : Sites
  sourceTracks : sites.Tracks W S L
  targetTracks : sites.Tracks V T M
  height : Bool → ℝ → ℝ
  smooth : ∀ b, ContDiff ℝ ∞ (height b)
  periodic : ∀ b, Function.Periodic (height b) 1
  sourceFits : ∀ b, fits S (bits W sg S L (fun _ => b)) (height b)
  targetFits : ∀ b, fits T (bits V tg T M (fun _ => b)) (height b)
  placement : Placement S T height

theorem chart_corners {n m : ℕ} {W V : GPVPositionedWord} {sg tg : ℕ → Bool}
    {S : OneHole.PeriodicShadow n} {T : OneHole.PeriodicShadow m}
    {L : W.ActiveLabel ≃ Fin n} {M : V.ActiveLabel ≃ Fin m}
    (C : PullChart W V sg tg S T L M) (p : ℕ → Bool) :
    AmbientRelated (closedSource 1 0 (S.lift (bits W sg S L p)))
      (closedSource 1 0 (T.lift (bits V tg T M p))) := by
  let E := C.sites
  let h := E.mix C.height p
  have cs : Continuous h := (E.mix_smooth _ C.smooth p).continuous
  have ps := E.mix_periodic _ C.periodic p
  have old := canonical_height S _ h cs ps (E.mix_fits W sg S L C.sourceTracks _ C.sourceFits p)
  have newh := canonical_height T _ h cs ps (E.mix_fits V tg T M C.targetTracks _ C.targetFits p)
  obtain ⟨H,hh⟩ := C.placement.transport E
  exact ambientRelated_trans (ambientRelated_symm old) (ambientRelated_trans
    ⟨H,fun x => hh p (AddCircle.equivIco (1:ℝ) 0 x).val⟩ newh)

/-- Equality of the full signed singular values on different smooth
shadows and different active carriers. -/
theorem chart_value {G : Type*} [AddCommGroup G] {n m : ℕ} (v : Curve → G) (hv : Invariant v)
    {W V : GPVPositionedWord} (ho : W.Ordered) (hp : V.Ordered) (same : W.chordLabels = V.chordLabels)
    {sg tg : ℕ → Bool} {S : OneHole.PeriodicShadow n} {T : OneHole.PeriodicShadow m}
    {L : W.ActiveLabel ≃ Fin n} {M : V.ActiveLabel ≃ Fin m}
    (C : PullChart W V sg tg S T L M) : value v W sg S L = value v V tg T M := by
  have inv : Invariant (fun J => v J-v unknot) :=
    fun K J hk h => congrArg (fun a => a-v unknot) (hv K J hk h)
  unfold value
  rw [wordValue_named W ho,wordValue_named V hp,congrArg namedLabels same]
  apply congrArg (signedSum _)
  funext p
  exact extended_ambient _ inv (chart_corners C p)

end
end KnotRemanence.Oriented.PullValue
