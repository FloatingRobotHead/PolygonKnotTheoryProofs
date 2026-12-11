import TrexagonCompat
import Trefoil.ClassifiedLoss
import NondevelopableSites

namespace Trefoil.OneHole.Extraction

open Set Filter Nondevelopable
open scoped Topology
open private triple_independent from Trefoil.TangentRulingJets
noncomputable section

theorem FullLineTracking.nondevelopable_frame
    {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t)
    (rank : rulingDet K R.endpoint a ≠ 0) :
    LinearIndependent ℝ ![K.curve t - K.curve a, deriv K.curve a,
      deriv R.endpoint a • deriv K.curve t - deriv K.curve a] := by
  have independent : LinearIndependent ℝ ![deriv K.curve a,
      K.curve t - K.curve a, deriv R.endpoint a • deriv K.curve t] := by
    simpa only [R.atAnchor] using! triple_independent rank
  apply Fintype.linearIndependent_iff.mpr
  intro c relation j
  simp only [Fin.sum_univ_three] at relation
  have relation' :
      (c 1-c 2) • deriv K.curve a + c 0 • (K.curve t-K.curve a) +
        c 2 • (deriv R.endpoint a • deriv K.curve t) = 0 := by
    calc
      _ = c 0 • (K.curve t-K.curve a) + c 1 • deriv K.curve a +
          c 2 • (deriv R.endpoint a • deriv K.curve t-deriv K.curve a) := by module
      _ = 0 := relation
  have coefficients := Fintype.linearIndependent_iff.mp independent
    ![c 1-c 2,c 0,c 2] (by simpa only [Fin.sum_univ_three] using! relation')
  have h0 : c 0=0 := coefficients 1
  have h2 : c 2=0 := coefficients 2
  have h1 : c 1=0 := by
    have h : c 1-c 2=0 := coefficients 0
    simpa only [h2,sub_zero] using! h
  fin_cases j <;> assumption

theorem TrackedHit.nondevelopable_tangent
    {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t}
    (P : TrackedHit R u z) (rank : rulingDet K R.endpoint a ≠ 0) :
    ∃ l : ℝ, l ≠ 0 ∧ TangentAt K (K.curve t-K.curve a)
      (deriv K.curve a)
      (deriv R.endpoint a • deriv K.curve t-deriv K.curve a) u z l := by
  have moving := (P.lateral (R.no_focus_of_rank_three rank z)).1
  refine ⟨(deriv P.g a)⁻¹, inv_ne_zero moving, deriv P.h a / deriv P.g a, ?_⟩
  have velocity : deriv P.g a • deriv K.curve u =
      (1-z) • deriv K.curve a + z • (deriv R.endpoint a • deriv K.curve t) +
        deriv P.h a • (K.curve t-K.curve a) := by
    simpa only [lineVelocity,R.atAnchor] using! P.velocity
  calc
    deriv K.curve u = (deriv P.g a)⁻¹ • (deriv P.g a • deriv K.curve u) := by
      rw [smul_smul,inv_mul_cancel₀ moving,one_smul]
    _ = (deriv P.g a)⁻¹ •
        ((1-z) • deriv K.curve a + z • (deriv R.endpoint a • deriv K.curve t) +
          deriv P.h a • (K.curve t-K.curve a)) := by rw [velocity]
    _ = (deriv P.h a / deriv P.g a) • (K.curve t-K.curve a) +
        (deriv P.g a)⁻¹ • (deriv K.curve a +
          z • (deriv R.endpoint a • deriv K.curve t-deriv K.curve a)) := by
      simp only [div_eq_mul_inv]
      module

theorem ContactRuling.nondevelopable_wallData
    {K : AnalyticKnot} {a t : ℝ} (data : ContactRuling K a t)
    (ha : a ∈ Ico (0:ℝ) 1) (span : t<a+1)
    (rank : rulingDet K data.tracking.endpoint a ≠ 0) :
    ∃ F : WallData K a t, F.U=deriv K.curve a ∧
      F.W=deriv data.tracking.endpoint a • deriv K.curve t-deriv K.curve a := by
  classical
  let R := data.tracking
  have tangent (u z : ℝ) (hit : K.curve u=edge (K.curve a) (K.curve t) z) :
      ∃ l : ℝ, l≠0 ∧ TangentAt K (K.curve t-K.curve a) (deriv K.curve a)
        (deriv R.endpoint a • deriv K.curve t-deriv K.curve a) u z l := by
    obtain ⟨P⟩ := R.hit hit
    exact P.nondevelopable_tangent rank
  have physical (s : ℝ) : ∃ x l : ℝ, s∈physicalSites K a t →
      x∈Ioo (0:ℝ) 1 ∧ K.curve s=edge (K.curve a) (K.curve t) x ∧ l≠0 ∧
      TangentAt K (K.curve t-K.curve a) (deriv K.curve a)
        (deriv R.endpoint a • deriv K.curve t-deriv K.curve a) s x l := by
    by_cases hs : s∈physicalSites K a t
    · obtain ⟨x,hx,hit⟩ := hs.2
      obtain ⟨l,nz,tan⟩ := tangent s x hit
      exact ⟨x,l,fun _ => ⟨hx,hit,nz,tan⟩⟩
    · exact ⟨0,0,fun h => (hs h).elim⟩
  choose x l actual using physical
  obtain ⟨la,nza,tana⟩ := tangent a 0 (by simp [edge])
  obtain ⟨lt,nzt,tant⟩ := tangent t 1 (by simp [edge])
  refine ⟨{
    U := deriv K.curve a
    W := deriv R.endpoint a • deriv K.curve t-deriv K.curve a
    independent := R.nondevelopable_frame rank
    anchor := ha
    turn := span
    x := x
    speed := l
    frac := fun s hs => (actual s hs).1
    hit := fun s hs => (actual s hs).2.1
    nonzero := fun s hs => (actual s hs).2.2.1
    tangent := fun s hs => (actual s hs).2.2.2
    anchorSpeed := la
    endSpeed := lt
    anchorNonzero := nza
    endNonzero := nzt
    anchorTangent := tana
    endTangent := tant }, rfl, rfl⟩

end
end Trefoil.OneHole.Extraction
