import IntrexagonAvailability436
import IntrexagonReversedChords436
import IntrexagonSecantCenters436
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ordering the contacts by changing the return

A radial projection in a positive linear chart preserves proper convex
combinations and identifies transverse original chords with interior
projected hull directions. Moving the return endpoint within two such hulls
preserves both conditions. A countably generic original center permits the
moved endpoint to be chosen so that its full secant contains no third point.

For two available original intervals, reversed spatial order gives six
original trefoil vertices. If a later physical contact precedes the first
available contact, change the return to that later original contact and then
perturb it slightly. This gives reversed chords in cyclic source order.
Consequently, in the absence of six trefoil vertices, the first available
contact precedes both the second one and every source-later physical contact.

All geometric availability assertions retain strictly interior original
source endpoints, proper chord and return parameters, and endpoint plane
transversality. The final contact-order theorem is `available_contacts_order`.
-/

namespace Intrexagon.ContactOrder

open Set Filter Trefoil
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projection from `D` in the chart with positive linear depth `ρ`. -/
def radialProjection (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) (D X : E) : F :=
  (ρ (X - D))⁻¹ • P (X - D)

/-- The depth of an affine combination is the corresponding affine combination
of the two endpoint depths. -/
theorem depth_affineCombination (ρ : E →L[ℝ] ℝ) (D A Q : E) (t : ℝ) :
    ρ ((1-t) • A + t • Q - D) =
      (1-t) * ρ (A-D) + t * ρ (Q-D) := by
  have h : (1-t) • A + t • Q - D = (1-t) • (A-D) + t • (Q-D) := by module
  rw [h, map_add, map_smul, map_smul]
  rfl

/-- Every interior point of a segment with positive endpoint depths has
positive depth. -/
theorem depth_affineCombination_pos (ρ : E →L[ℝ] ℝ) {D A Q : E} {t : ℝ}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < ρ ((1-t) • A + t • Q - D) := by
  rw [depth_affineCombination]
  exact add_pos (mul_pos (sub_pos.mpr ht.2) hA) (mul_pos ht.1 hQ)

/-- The exact two positive weights supplied by a change of radial center. -/
theorem radial_weights (ρ : E →L[ℝ] ℝ) {D A Q : E} {t : ℝ}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1) :
    let d := ρ ((1-t) • A + t • Q - D)
    0 < (1-t) * ρ (A-D) / d ∧
    0 < t * ρ (Q-D) / d ∧
    (1-t) * ρ (A-D) / d + t * ρ (Q-D) / d = 1 := by
  dsimp only
  have hd := depth_affineCombination_pos ρ hA hQ ht
  refine ⟨div_pos (mul_pos (sub_pos.mpr ht.2) hA) hd,
    div_pos (mul_pos ht.1 hQ) hd, ?_⟩
  rw [← add_div, ← depth_affineCombination]
  exact div_self hd.ne'

/-- Positive radial projection preserves a segment with its exact projective
weights. The statement holds in any real normed vector spaces. -/
theorem radialProjection_affineCombination
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q : E} {t : ℝ}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1) :
    radialProjection ρ P D ((1-t) • A + t • Q) =
      ((1-t) * ρ (A-D) / ρ ((1-t) • A + t • Q-D)) • radialProjection ρ P D A +
      (t * ρ (Q-D) / ρ ((1-t) • A + t • Q-D)) • radialProjection ρ P D Q := by
  have hd := depth_affineCombination_pos ρ hA hQ ht
  have centered : (1-t) • A + t • Q - D = (1-t) • (A-D) + t • (Q-D) := by module
  have left : ((1-t) * ρ (A-D) / ρ ((1-t) • A + t • Q-D)) * (ρ (A-D))⁻¹ =
      (ρ ((1-t) • A + t • Q-D))⁻¹ * (1-t) := by
    field_simp
  have right : (t * ρ (Q-D) / ρ ((1-t) • A + t • Q-D)) * (ρ (Q-D))⁻¹ =
      (ρ ((1-t) • A + t • Q-D))⁻¹ * t := by
    field_simp
  unfold radialProjection
  rw [show P ((1-t) • A + t • Q - D) =
      (1-t) • P (A-D) + t • P (Q-D) by
    rw [centered, map_add, map_smul, map_smul]]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, left, right]

/-- The direction of a point strictly between `A` and `Q` is interior to any
convex set that contains the direction of `Q` and contains that of `A` in its
interior. This is the central geometric step when the return center changes. -/
theorem change_return_mem_interior
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q : E} {t : ℝ} {H : Set F}
    (hH : Convex ℝ H) (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D))
    (ht : t ∈ Ioo (0:ℝ) 1)
    (inside : radialProjection ρ P D A ∈ interior H)
    (mem : radialProjection ρ P D Q ∈ H) :
    radialProjection ρ P D ((1-t) • A + t • Q) ∈ interior H := by
  rw [radialProjection_affineCombination ρ P hA hQ ht]
  obtain ⟨ha, hb, hs⟩ := radial_weights ρ hA hQ ht
  exact hH.combo_interior_self_mem_interior inside mem ha hb.le hs

/-- The preceding statement specialized to the convex hull of projected
original points. -/
theorem change_return_mem_hull_interior
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q : E} {t : ℝ} {S : Set E}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1)
    (inside : radialProjection ρ P D A ∈
      interior (convexHull ℝ (radialProjection ρ P D '' S))) (mem : Q ∈ S) :
    radialProjection ρ P D ((1-t) • A + t • Q) ∈
      interior (convexHull ℝ (radialProjection ρ P D '' S)) := by
  apply change_return_mem_interior ρ P (convex_convexHull ℝ _) hA hQ ht inside
  exact subset_convexHull ℝ _ (mem_image_of_mem _ mem)

/-- Projection is continuous at every point of positive depth. -/
theorem continuousAt_radialProjection
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D X : E} (hX : 0 < ρ (X-D)) :
    ContinuousAt (radialProjection ρ P D) X := by
  unfold radialProjection
  exact ((ρ.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).inv₀ hX.ne').smul
    (P.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))

/-- Interior hull membership persists while the terminal point moves. -/
theorem eventually_radialProjection_mem_interior
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D X : E} {H : Set F}
    (hX : 0 < ρ (X-D)) (inside : radialProjection ρ P D X ∈ interior H) :
    ∀ᶠ Y in 𝓝 X, 0 < ρ (Y-D) ∧ radialProjection ρ P D Y ∈ interior H := by
  have positive : ∀ᶠ Y in 𝓝 X, 0 < ρ (Y-D) :=
    (ρ.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).eventually
      (Ioi_mem_nhds hX)
  exact positive.and ((continuousAt_radialProjection ρ P hX).eventually
    (isOpen_interior.mem_nhds inside))

/-- The same perturbation of the return endpoint preserves two hull conditions
at once. This allows a subsequent finite-center avoidance choice. -/
theorem change_return_two_hulls_persist
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q₁ Q₂ X : E} {t₁ t₂ : ℝ}
    {S₁ S₂ : Set E}
    (hA : 0 < ρ (A-D)) (hQ₁ : 0 < ρ (Q₁-D)) (hQ₂ : 0 < ρ (Q₂-D))
    (ht₁ : t₁ ∈ Ioo (0:ℝ) 1) (ht₂ : t₂ ∈ Ioo (0:ℝ) 1)
    (eq₁ : X = (1-t₁) • A + t₁ • Q₁) (eq₂ : X = (1-t₂) • A + t₂ • Q₂)
    (inside₁ : radialProjection ρ P D A ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₁)))
    (inside₂ : radialProjection ρ P D A ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₂)))
    (mem₁ : Q₁ ∈ S₁) (mem₂ : Q₂ ∈ S₂) :
    ∀ᶠ Y in 𝓝 X, 0 < ρ (Y-D) ∧
      radialProjection ρ P D Y ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₁)) ∧
      radialProjection ρ P D Y ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₂)) := by
  have positive : 0 < ρ (X-D) := eq₁ ▸ depth_affineCombination_pos ρ hA hQ₁ ht₁
  have first : radialProjection ρ P D X ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₁)) := by
    rw [eq₁]
    exact change_return_mem_hull_interior ρ P hA hQ₁ ht₁ inside₁ mem₁
  have second : radialProjection ρ P D X ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₂)) := by
    rw [eq₂]
    exact change_return_mem_hull_interior ρ P hA hQ₂ ht₂ inside₂ mem₂
  filter_upwards [eventually_radialProjection_mem_interior ρ P positive first,
    eventually_radialProjection_mem_interior ρ P positive second] with Y h₁ h₂
  exact ⟨h₁.1, h₁.2, h₂.2⟩


/-- The differential of radial projection, evaluated along an original arc. -/
theorem radialProjection_hasDerivAt
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) (D : E)
    {γ : ℝ → E} {s : ℝ} {v : E} (hγ : HasDerivAt γ v s)
    (depth : ρ (γ s-D) ≠ 0) :
    HasDerivAt (fun t => radialProjection ρ P D (γ t))
      ((ρ (γ s-D))⁻¹ • (P v - ρ v • radialProjection ρ P D (γ s))) s := by
  have hρ := ρ.hasFDerivAt.comp_hasDerivAt s (hγ.sub_const D)
  have hP := P.hasFDerivAt.comp_hasDerivAt s (hγ.sub_const D)
  convert (hρ.inv depth).smul hP using 1
  · rfl
  · simp only [radialProjection,Function.comp_apply,Pi.inv_apply,smul_sub,smul_smul,div_eq_mul_inv]
    module

/-- A projected proper chord lifts to a positive linear combination of its
original endpoint rays. When both endpoints precede the target in radial
depth, the coefficient sum exceeds one. -/
theorem positive_ray_combination
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {D A B R : E} {t : ℝ}
    (ha : 0 < ρ (A-D)) (hb : 0 < ρ (B-D)) (hr : 0 < ρ (R-D))
    (beforeA : ρ (A-D) < ρ (R-D)) (beforeB : ρ (B-D) < ρ (R-D))
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hit : radialProjection ρ P D R =
      (1-t) • radialProjection ρ P D A + t • radialProjection ρ P D B) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ 1 < c+d ∧
      R-D = c • (A-D)+d • (B-D) := by
  let c := ρ (R-D)*(1-t)/ρ (A-D)
  let d := ρ (R-D)*t/ρ (B-D)
  have cp : 0 < c := div_pos (mul_pos hr (sub_pos.mpr ht.2)) ha
  have dp : 0 < d := div_pos (mul_pos hr ht.1) hb
  have cl : 1-t<c := by
    apply (lt_div_iff₀ ha).mpr
    nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr beforeA)]
  have dl : t<d := by
    apply (lt_div_iff₀ hb).mpr
    nlinarith only [mul_pos ht.1 (sub_pos.mpr beforeB)]
  refine ⟨c,d,cp,dp,by linarith,?_⟩
  apply chart
  apply Prod.ext
  · change ρ (R-D)=ρ (c • (A-D)+d • (B-D))
    simp only [map_add,map_smul,smul_eq_mul]
    dsimp [c,d]
    field_simp
    ring
  · change P (R-D)=P (c • (A-D)+d • (B-D))
    rw [map_add,map_smul,map_smul]
    have eq := congrArg (fun Z : F => ρ (R-D) • Z) hit
    simp only [radialProjection,smul_add,smul_smul,mul_inv_cancel₀ hr.ne',one_smul] at eq
    simpa only [c,d,div_eq_mul_inv,mul_assoc] using eq

/-- Positive ray coefficients whose sum exceeds one give a proper chord
intersection on the open return, with explicit parameters. -/
theorem chord_of_positive_ray_combination {D A B R : E} {c d : ℝ}
    (hc : 0<c) (hd : 0<d) (total : 1<c+d)
    (hit : R-D=c • (A-D)+d • (B-D)) :
    ∃ t∈Ioo (0:ℝ) 1, ∃ r∈Ioo (0:ℝ) 1,
      (1-t) • A+t • B = (1-r) • D+r • R := by
  have pos := add_pos hc hd
  let t := d/(c+d)
  let r := 1/(c+d)
  have left : 1-t=c/(c+d) := by dsimp [t]; field_simp; ring
  refine ⟨t,⟨div_pos hd pos,(div_lt_one pos).mpr (by linarith)⟩,
    r,⟨div_pos one_pos pos,(div_lt_one pos).mpr total⟩,?_⟩
  apply (sub_left_inj (a:=D)).mp
  calc
    (1-t) • A+t • B-D = (1-t) • (A-D)+t • (B-D) := by module
    _ = r • (c • (A-D)+d • (B-D)) := by
      rw [left]
      dsimp [t,r]
      simp only [smul_add,smul_smul,div_eq_mul_inv,one_mul]
      module
    _ = r • (R-D) := by rw [hit]
    _ = (1-r) • D+r • R-D := by module

/-- The vector before normalization is its positive depth times its radial
projection. -/
theorem depth_smul_projection (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    {D X : E} (hx : ρ (X-D) ≠ 0) :
    ρ (X-D) • radialProjection ρ P D X = P (X-D) := by
  simp only [radialProjection,smul_smul,mul_inv_cancel₀ hx,one_smul]

/-- Independent projected chord and tangent directions give independent
original endpoint rays and original tangent direction. -/
theorem independent_rays_of_projected_tangent
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    {D A B v : E} {dp : F}
    (ha : ρ (A-D) ≠ 0) (hb : ρ (B-D) ≠ 0)
    (derivative : dp=(ρ (A-D))⁻¹ •
      (P v-ρ v • radialProjection ρ P D A))
    (ind : LinearIndependent ℝ
      ![radialProjection ρ P D B-radialProjection ρ P D A,dp]) :
    LinearIndependent ℝ ![A-D,B-D,v] := by
  let T : E →L[ℝ] F := P - ρ.smulRight (radialProjection ρ P D A)
  have formula (X : E) : T X=P X-ρ X • radialProjection ρ P D A := rfl
  have ta : T (A-D)=0 := by rw [formula,depth_smul_projection ρ P ha,sub_self]
  have tb : T (B-D)=ρ (B-D) •
      (radialProjection ρ P D B-radialProjection ρ P D A) := by
    rw [formula,smul_sub,depth_smul_projection ρ P hb]
  have tv : T v=ρ (A-D) • dp := by
    rw [derivative,smul_smul,mul_inv_cancel₀ ha,one_smul,formula]
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have mapped := congrArg T eq
  simp only [Fin.sum_univ_three,map_add,map_smul,map_zero] at mapped
  change k 0 • T (A-D)+k 1 • T (B-D)+k 2 • T v=0 at mapped
  rw [ta,tb,tv,smul_zero,zero_add,smul_smul,smul_smul] at mapped
  have kill := Fintype.linearIndependent_iff.mp ind
    ![k 1*ρ (B-D),k 2*ρ (A-D)] (by simpa [Fin.sum_univ_two] using mapped)
  have k1 : k 1=0 := (mul_eq_zero.mp (kill 0)).resolve_right hb
  have k2 : k 2=0 := (mul_eq_zero.mp (kill 1)).resolve_right ha
  have depth := congrArg ρ eq
  simp only [Fin.sum_univ_three,map_add,map_smul,map_zero] at depth
  change k 0*ρ (A-D)+k 1*ρ (B-D)+k 2*ρ v=0 at depth
  rw [k1,k2,zero_mul,zero_mul,add_zero,add_zero] at depth
  have k0 : k 0=0 := (mul_eq_zero.mp depth).resolve_right ha
  fin_cases i <;> assumption

/-- Replacing two independent rays by their positive return combination and
chord direction preserves independence with the tangent. -/
theorem independent_return_chord {D A B R v : E} {c d : ℝ}
    (total : c+d ≠ 0) (hit : R-D=c • (A-D)+d • (B-D))
    (ind : LinearIndependent ℝ ![A-D,B-D,v]) :
    LinearIndependent ℝ ![R-D,B-A,v] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have combo : (k 0*c-k 1) • (A-D)+(k 0*d+k 1) • (B-D)+k 2 • v=0 := by
    calc
      _ = k 0 • (R-D)+k 1 • (B-A)+k 2 • v := by rw [hit]; module
      _ = 0 := by simpa [Fin.sum_univ_three] using eq
  have kill := Fintype.linearIndependent_iff.mp ind ![k 0*c-k 1,k 0*d+k 1,k 2]
    (by simpa [Fin.sum_univ_three] using combo)
  have e0 : k 0*c-k 1=0 := kill 0
  have e1 : k 0*d+k 1=0 := kill 1
  have k2 : k 2=0 := kill 2
  have times : k 0*(c+d)=0 := by linarith only [e0,e1]
  have k0 : k 0=0 := (mul_eq_zero.mp times).resolve_right total
  have k1 : k 1=0 := by rw [k0] at e1; simpa using e1
  fin_cases i <;> assumption


/-- The analogous ray independence statement at the second endpoint. -/
theorem independent_rays_of_projected_tangent_right
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    {D A B v : E} {dp : F}
    (ha : ρ (A-D) ≠ 0) (hb : ρ (B-D) ≠ 0)
    (derivative : dp=(ρ (B-D))⁻¹ •
      (P v-ρ v • radialProjection ρ P D B))
    (ind : LinearIndependent ℝ
      ![radialProjection ρ P D B-radialProjection ρ P D A,dp]) :
    LinearIndependent ℝ ![A-D,B-D,v] := by
  have reversed : LinearIndependent ℝ
      ![radialProjection ρ P D A-radialProjection ρ P D B,dp] := by
    simpa only [neg_sub] using (LinearIndependent.pair_neg_left_iff.mpr ind)
  have rays := independent_rays_of_projected_tangent ρ P hb ha derivative reversed
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have kill := Fintype.linearIndependent_iff.mp rays ![k 1,k 0,k 2]
    (by simpa [Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using eq)
  fin_cases i
  · exact kill 1
  · exact kill 0
  · exact kill 2

/-- An analytic projected original arc containing the target direction in
its hull supplies a proper original chord crossing the open return.
The crossing plane is transverse at both original endpoints. -/
theorem original_chord_from_hull
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {D R : Space} {a b : ℝ} (ab : a<b)
    (positive : ∀ s∈Icc a b, 0<ρ (K.curve s-D))
    (before : ∀ s∈Icc a b, ρ (K.curve s-D)<ρ (R-D))
    (avoid : ∀ s∈Icc a b, radialProjection ρ P D (K.curve s) ≠ radialProjection ρ P D R)
    (inside : radialProjection ρ P D R ∈ interior (convexHull ℝ
      ((fun s => radialProjection ρ P D (K.curve s)) '' Icc a b))) :
    ∃ u∈Ioo a b, ∃ v∈Ioo a b, u<v ∧
      ∃ t∈Ioo (0:ℝ) 1, ∃ r∈Ioo (0:ℝ) 1,
        edge (K.curve u) (K.curve v) t = edge D R r ∧
        LinearIndependent ℝ ![R-D,K.curve v-K.curve u,deriv K.curve u] ∧
        LinearIndependent ℝ ![R-D,K.curve v-K.curve u,deriv K.curve v] := by
  let f := fun s => radialProjection ρ P D (K.curve s)
  have af : AnalyticOnNhd ℝ f (Icc a b) :=
    Trefoil.Intrexagon.Availability.projected_knot_analyticOnNhd K ρ P positive
  obtain ⟨u,hu,_,v,hv,_,uv,t,ht,hit,tu,tv⟩ :=
    Trefoil.Intrexagon.Availability.proper_transverse_chord_avoiding_finite ab af avoid inside
      (finite_empty : (∅ : Set ℝ).Finite)
  have ucc := Ioo_subset_Icc_self hu
  have vcc := Ioo_subset_Icc_self hv
  have hp := lt_trans (positive u ucc) (before u ucc)
  obtain ⟨c,d,hc,hd,total,combo⟩ := positive_ray_combination ρ P chart
    (positive u ucc) (positive v vcc) hp (before u ucc) (before v vcc) ht hit.symm
  obtain ⟨t',ht',r,hr,crossing⟩ := chord_of_positive_ray_combination hc hd total combo
  have du := (radialProjection_hasDerivAt ρ P D
    (K.analytic u trivial).differentiableAt.hasDerivAt (positive u ucc).ne').deriv
  have dv := (radialProjection_hasDerivAt ρ P D
    (K.analytic v trivial).differentiableAt.hasDerivAt (positive v vcc).ne').deriv
  have ru := independent_rays_of_projected_tangent ρ P
    (positive u ucc).ne' (positive v vcc).ne' du tu
  have rv := independent_rays_of_projected_tangent_right ρ P
    (positive u ucc).ne' (positive v vcc).ne' dv tv
  exact ⟨u,hu,v,hv,uv,t',ht',r,hr,crossing,
    independent_return_chord (ne_of_gt (lt_trans zero_lt_one total)) combo ru,
    independent_return_chord (ne_of_gt (lt_trans zero_lt_one total)) combo rv⟩

/-- Strict radial depth bounds pass to every proper original chord. -/
theorem chord_depth_between (ρ : E →L[ℝ] ℝ)
    {D A B : E} {lo hi t : ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (ha : ρ (A-D)∈Ioo lo hi) (hb : ρ (B-D)∈Ioo lo hi) :
    ρ ((1-t) • A+t • B-D)∈Ioo lo hi := by
  rw [depth_affineCombination]
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha.1),
      mul_pos ht.1 (sub_pos.mpr hb.1)]
  · nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha.2),
      mul_pos ht.1 (sub_pos.mpr hb.2)]


/-- Two source-ordered intervals whose radial depths are oppositely ordered
supply the six original vertices as soon as both projected hulls contain the
return direction. -/
theorem hexagon_of_two_ordered_hulls
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {a₀ a₁ b₁ a₂ b₂ d₀ σ : ℝ}
    (ab₁ : a₁<b₁) (ab₂ : a₂<b₂)
    (source : a₀≤a₁ ∧ b₁≤a₂ ∧ b₂≤d₀) (span : d₀<a₀+1)
    (positive₁ : ∀s∈Icc a₁ b₁, 0<ρ (K.curve s-K.curve a₀))
    (positive₂ : ∀s∈Icc a₂ b₂, 0<ρ (K.curve s-K.curve a₀))
    (before₁ : ∀s∈Icc a₁ b₁, ρ (K.curve s-K.curve a₀)<ρ (K.curve d₀-K.curve a₀))
    (before₂ : ∀s∈Icc a₂ b₂, ρ (K.curve s-K.curve a₀)<ρ (K.curve d₀-K.curve a₀))
    (depth₁ : ∀s∈Icc a₁ b₁, σ<ρ (K.curve s-K.curve a₀))
    (depth₂ : ∀s∈Icc a₂ b₂, ρ (K.curve s-K.curve a₀)<σ)
    (avoid₁ : ∀s∈Icc a₁ b₁, radialProjection ρ P (K.curve a₀) (K.curve s) ≠
      radialProjection ρ P (K.curve a₀) (K.curve d₀))
    (avoid₂ : ∀s∈Icc a₂ b₂, radialProjection ρ P (K.curve a₀) (K.curve s) ≠
      radialProjection ρ P (K.curve a₀) (K.curve d₀))
    (inside₁ : radialProjection ρ P (K.curve a₀) (K.curve d₀) ∈ interior (convexHull ℝ
      ((fun s => radialProjection ρ P (K.curve a₀) (K.curve s)) '' Icc a₁ b₁)))
    (inside₂ : radialProjection ρ P (K.curve a₀) (K.curve d₀) ∈ interior (convexHull ℝ
      ((fun s => radialProjection ρ P (K.curve a₀) (K.curve s)) '' Icc a₂ b₂))) :
    HasTrefoilHexagon K := by
  obtain ⟨cm,hcm,cp,hcp,cc,v,hv,c,hc,meetC,_,transC⟩ :=
    original_chord_from_hull K ρ P chart ab₁ positive₁ before₁ avoid₁ inside₁
  obtain ⟨bm,hbm,bp,hbp,bb,w,hw,b,hb,meetB,transBm,transBp⟩ :=
    original_chord_from_hull K ρ P chart ab₂ positive₂ before₂ avoid₂ inside₂
  have cmcc := Ioo_subset_Icc_self hcm
  have cpcc := Ioo_subset_Icc_self hcp
  have bmcc := Ioo_subset_Icc_self hbm
  have bpcc := Ioo_subset_Icc_self hbp
  have pc := chord_depth_between ρ hv
    ⟨depth₁ cm cmcc,before₁ cm cmcc⟩ ⟨depth₁ cp cpcc,before₁ cp cpcc⟩
  have pb := chord_depth_between ρ hw
    ⟨positive₂ bm bmcc,depth₂ bm bmcc⟩ ⟨positive₂ bp bpcc,depth₂ bp bpcc⟩
  change ρ (edge (K.curve cm) (K.curve cp) v-K.curve a₀)∈_ at pc
  change ρ (edge (K.curve bm) (K.curve bp) w-K.curve a₀)∈_ at pb
  rw [meetC] at pc
  rw [meetB] at pb
  simp only [edge,depth_affineCombination,sub_self,map_zero,mul_zero,zero_add] at pc pb
  have positiveR := lt_trans (positive₁ cm cmcc) (before₁ cm cmcc)
  have bc : b<c := by nlinarith [lt_trans pb.2 pc.1]
  apply Intrexagon.ReversedChords.hexagon_of_two_reversed_chords K
    ⟨lt_of_le_of_lt source.1 hcm.1,cc,
      lt_of_lt_of_le hcp.2 (source.2.1.trans hbm.1.le),bb,
      lt_of_lt_of_le hbp.2 source.2.2⟩ span hv hw hb.1 bc hc.2
      meetC meetB transC transBm transBp

/-- Equality of two directions in an injective chart makes the original
rays proportional with their exact positive depth ratio. -/
theorem ray_eq_of_radialProjection_eq
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {D X Y : E} (hx : ρ (X-D) ≠ 0) (hy : ρ (Y-D) ≠ 0)
    (eq : radialProjection ρ P D X=radialProjection ρ P D Y) :
    X-D=(ρ (X-D)/ρ (Y-D)) • (Y-D) := by
  apply chart
  apply Prod.ext
  · change ρ (X-D)=ρ ((ρ (X-D)/ρ (Y-D)) • (Y-D))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy]
  · change P (X-D)=P ((ρ (X-D)/ρ (Y-D)) • (Y-D))
    rw [map_smul]
    have e := congrArg (fun p : F => ρ (X-D) • p) eq
    simpa only [radialProjection,smul_smul,mul_inv_cancel₀ hx,one_smul,div_eq_mul_inv] using e

/-- A contact-free full secant avoids every original arc strictly between
its center and endpoint in radial depth. -/
theorem unobstructed_avoids_projection
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {d r s : ℝ} (clear : r ∉ Trefoil.Intrexagon.obstructedSecants K d)
    (positive : 0<ρ (K.curve s-K.curve d))
    (before : ρ (K.curve s-K.curve d)<ρ (K.curve r-K.curve d)) :
    radialProjection ρ P (K.curve d) (K.curve s) ≠
      radialProjection ρ P (K.curve d) (K.curve r) := by
  intro eq
  have hr := lt_trans positive before
  have ray := ray_eq_of_radialProjection_eq ρ P chart positive.ne' hr.ne' eq
  let z := ρ (K.curve s-K.curve d)/ρ (K.curve r-K.curve d)
  have zp : 0<z := div_pos positive hr
  have zl : z<1 := (div_lt_one hr).mpr before
  apply clear
  refine ⟨s,z,zp.ne',ne_of_lt zl,?_,?_⟩
  · change K.curve s=(1-z) • K.curve d+z • K.curve r
    calc
      K.curve s = K.curve d+(K.curve s-K.curve d) := by module
      _ = K.curve d+z • (K.curve r-K.curve d) := by rw [ray]
      _ = _ := by module
  · intro equal
    rw [equal,sub_self,map_zero] at positive
    exact lt_irrefl _ positive


/-- Changing the return preserves the two original hull conditions, admits
an arbitrarily close contact-free original endpoint, and yields six original
vertices. Only countability of obstructed secants at the fixed center is used.
The two depth bands encode the reversed order of the physical contacts. -/
theorem hexagon_after_changing_return
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {A : Space} {d f a₁ b₁ a₂ b₂ q₁ q₂ t₁ t₂ σ U : ℝ}
    (countable : (Trefoil.Intrexagon.obstructedSecants K d).Countable)
    (ab₁ : a₁<b₁) (ab₂ : a₂<b₂)
    (source : d-1≤a₁ ∧ b₁≤a₂ ∧ b₂<f ∧ f<d)
    (positiveA : 0<ρ (A-K.curve d))
    (positive₁ : ∀s∈Icc a₁ b₁, 0<ρ (K.curve s-K.curve d))
    (positive₂ : ∀s∈Icc a₂ b₂, 0<ρ (K.curve s-K.curve d))
    (upper₁ : ∀s∈Icc a₁ b₁, ρ (K.curve s-K.curve d)<U)
    (upper₂ : ∀s∈Icc a₂ b₂, ρ (K.curve s-K.curve d)<U)
    (beyond : U<ρ (K.curve f-K.curve d))
    (depth₁ : ∀s∈Icc a₁ b₁, σ<ρ (K.curve s-K.curve d))
    (depth₂ : ∀s∈Icc a₂ b₂, ρ (K.curve s-K.curve d)<σ)
    (hq₁ : q₁∈Icc a₁ b₁) (hq₂ : q₂∈Icc a₂ b₂)
    (ht₁ : t₁∈Ioo (0:ℝ) 1) (ht₂ : t₂∈Ioo (0:ℝ) 1)
    (eq₁ : K.curve f=(1-t₁) • A+t₁ • K.curve q₁)
    (eq₂ : K.curve f=(1-t₂) • A+t₂ • K.curve q₂)
    (inside₁ : radialProjection ρ P (K.curve d) A ∈ interior (convexHull ℝ
      ((fun s => radialProjection ρ P (K.curve d) (K.curve s)) '' Icc a₁ b₁)))
    (inside₂ : radialProjection ρ P (K.curve d) A ∈ interior (convexHull ℝ
      ((fun s => radialProjection ρ P (K.curve d) (K.curve s)) '' Icc a₂ b₂))) :
    HasTrefoilHexagon K := by
  have hulls := change_return_two_hulls_persist ρ P positiveA
    (positive₁ q₁ hq₁) (positive₂ q₂ hq₂) ht₁ ht₂ eq₁ eq₂
    (S₁:=K.curve '' Icc a₁ b₁) (S₂:=K.curve '' Icc a₂ b₂)
    (by simpa only [image_image,Function.comp_def] using inside₁)
    (by simpa only [image_image,Function.comp_def] using inside₂)
    (mem_image_of_mem _ hq₁) (mem_image_of_mem _ hq₂)
  have ck : ContinuousAt K.curve f := (K.analytic f trivial).differentiableAt.continuousAt
  have nearHulls := ck.eventually hulls
  have nearDepth : ∀ᶠs in 𝓝 f, U<ρ (K.curve s-K.curve d) :=
    (ρ.continuous.continuousAt.comp (ck.sub continuousAt_const)).eventually
      (Ioi_mem_nhds beyond)
  have nearSource : ∀ᶠs in 𝓝 f, s∈Ioo b₂ d :=
    isOpen_Ioo.mem_nhds ⟨source.2.2.1,source.2.2.2⟩
  obtain ⟨r,⟨hr,hUpper,geo⟩,clear⟩ := Trefoil.Intrexagon.choose_unobstructed_endpoint countable
    (nearSource.and (nearDepth.and nearHulls))
  have centerEq : K.curve (d-1)=K.curve d := by
    simpa only [sub_add_cancel] using (K.periodic (d-1)).symm
  apply hexagon_of_two_ordered_hulls K ρ P chart (a₀:=d-1) (d₀:=r) (σ:=σ)
    ab₁ ab₂ ⟨source.1,source.2.1,hr.1.le⟩ (by linarith [hr.2])
  all_goals simp only [centerEq]
  · exact positive₁
  · exact positive₂
  · intro s hs
    exact lt_trans (upper₁ s hs) hUpper
  · intro s hs
    exact lt_trans (upper₂ s hs) hUpper
  · exact depth₁
  · exact depth₂
  · intro s hs
    exact unobstructed_avoids_projection K ρ P chart clear (positive₁ s hs)
      (lt_trans (upper₁ s hs) hUpper)
  · intro s hs
    exact unobstructed_avoids_projection K ρ P chart clear (positive₂ s hs)
      (lt_trans (upper₂ s hs) hUpper)
  · simpa only [image_image,Function.comp_def] using geo.2.1
  · simpa only [image_image,Function.comp_def] using geo.2.2


/-- An injective radial chart also reflects transverse tangent directions. -/
theorem independent_projected_tangent_of_rays
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {D A B v : E} {dp : F}
    (ha : ρ (A-D) ≠ 0) (hb : ρ (B-D) ≠ 0)
    (derivative : dp=(ρ (A-D))⁻¹ •
      (P v-ρ v • radialProjection ρ P D A))
    (ind : LinearIndependent ℝ ![A-D,B-D,v]) :
    LinearIndependent ℝ ![radialProjection ρ P D B-radialProjection ρ P D A,dp] := by
  let T : E →L[ℝ] F := P-ρ.smulRight (radialProjection ρ P D A)
  have formula (X : E) : T X=P X-ρ X • radialProjection ρ P D A := rfl
  have tb : T (B-D)=ρ (B-D) •
      (radialProjection ρ P D B-radialProjection ρ P D A) := by
    rw [formula,smul_sub,depth_smul_projection ρ P hb]
  have tv : T v=ρ (A-D) • dp := by
    rw [derivative,smul_smul,mul_inv_cancel₀ ha,one_smul,formula]
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  let X := (k 0/ρ (B-D)) • (B-D)+(k 1/ρ (A-D)) • v
  have zero : T X=0 := by
    simp only [X,map_add,map_smul,tb,tv,smul_smul,div_mul_cancel₀ _ hb,div_mul_cancel₀ _ ha]
    simpa [Fin.sum_univ_two] using eq
  have ray : X=(ρ X/ρ (A-D)) • (A-D) := by
    apply chart
    apply Prod.ext
    · change ρ X=ρ ((ρ X/ρ (A-D)) • (A-D))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ha]
    · change P X=P ((ρ X/ρ (A-D)) • (A-D))
      rw [formula] at zero
      rw [map_smul,← depth_smul_projection ρ P ha,smul_smul,div_mul_cancel₀ _ ha]
      exact sub_eq_zero.mp zero
  have combo : -(ρ X/ρ (A-D)) • (A-D)+
      (k 0/ρ (B-D)) • (B-D)+(k 1/ρ (A-D)) • v=0 := by
    calc
      _ = -((ρ X/ρ (A-D)) • (A-D))+X := by dsimp [X]; module
      _ = 0 := by rw [←ray,neg_add_cancel]
  have kill := Fintype.linearIndependent_iff.mp ind
    ![-(ρ X/ρ (A-D)),k 0/ρ (B-D),k 1/ρ (A-D)]
    (by simpa [Fin.sum_univ_three] using combo)
  have k0 : k 0=0 := (div_eq_zero_iff.mp (kill 1)).resolve_right hb
  have k1 : k 1=0 := (div_eq_zero_iff.mp (kill 2)).resolve_right ha
  fin_cases i <;> assumption

/-- At a proper crossing, independence of the return, chord, and tangent
is equivalent to independence of the endpoint rays and the tangent. -/
theorem independent_rays_of_crossing {D A B R v : E} {t r : ℝ}
    (hr : r≠0)
    (hit : (1-t) • A+t • B=(1-r) • D+r • R)
    (ind : LinearIndependent ℝ ![R-D,B-A,v]) :
    LinearIndependent ℝ ![A-D,B-D,v] := by
  have centered : (1-t) • (A-D)+t • (B-D)=r • (R-D) := by
    calc
      _ = (1-t) • A+t • B-D := by module
      _ = (1-r) • D+r • R-D := by rw [hit]
      _ = _ := by module
  have first : A-D=r • (R-D)-t • (B-A) := by rw [←centered]; module
  have second : B-D=r • (R-D)+(1-t) • (B-A) := by rw [←centered]; module
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have combo : (r*(k 0+k 1)) • (R-D)+
      (-t*k 0+(1-t)*k 1) • (B-A)+k 2 • v=0 := by
    calc
      _ = k 0 • (A-D)+k 1 • (B-D)+k 2 • v := by rw [first,second]; module
      _ = 0 := by simpa [Fin.sum_univ_three] using eq
  have kill := Fintype.linearIndependent_iff.mp ind
    ![r*(k 0+k 1),-t*k 0+(1-t)*k 1,k 2]
    (by simpa [Fin.sum_univ_three] using combo)
  have sum : k 0+k 1=0 := (mul_eq_zero.mp (kill 0)).resolve_left hr
  have relation : -t*k 0+(1-t)*k 1=0 := kill 1
  have k0 : k 0=0 := by linear_combination (1-t)*sum-relation
  have k1 : k 1=0 := by linarith [sum]
  have k2 : k 2=0 := kill 2
  fin_cases i <;> assumption

/-- Projection is constant on a nonzero part of a ray from its center. -/
theorem radialProjection_from_center
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    {D R : E} {r : ℝ} (hr : r≠0) (hR : ρ (R-D)≠0) :
    radialProjection ρ P D ((1-r) • D+r • R)=radialProjection ρ P D R := by
  have centered : (1-r) • D+r • R-D=r • (R-D) := by module
  simp only [radialProjection,centered,map_smul,smul_eq_mul,smul_smul]
  congr 1
  field_simp

/-- A transverse original chord gives the corresponding interior projected
hull direction. Thus original geometric availability can be used from either
endpoint of the current return. -/
theorem hull_interior_of_original_chord
    (K : AnalyticKnot) (nonplanar : ¬ LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Bijective (fun x => (ρ x,P x)))
    {D R : Space} {a b u v t r : ℝ}
    (ab : a<b) (positive : ∀s∈Icc a b, 0<ρ (K.curve s-D))
    (hu : u∈Ioo a b) (hv : v∈Icc a b) (ht : t∈Ioo (0:ℝ) 1) (hr : 0<r)
    (hit : edge (K.curve u) (K.curve v) t=edge D R r)
    (trans : LinearIndependent ℝ ![R-D,K.curve v-K.curve u,deriv K.curve u]) :
    radialProjection ρ P D R∈interior (convexHull ℝ
      ((fun s => radialProjection ρ P D (K.curve s)) '' Icc a b)) := by
  let f := fun s => radialProjection ρ P D (K.curve s)
  have ucc := Ioo_subset_Icc_self hu
  have hdepth := depth_affineCombination_pos ρ (positive u ucc) (positive v hv) ht
  change 0<ρ (edge (K.curve u) (K.curve v) t-D) at hdepth
  rw [hit] at hdepth
  simp only [edge,depth_affineCombination,sub_self,map_zero,mul_zero,zero_add] at hdepth
  have positiveR : 0<ρ (R-D) := by nlinarith
  have rays := independent_rays_of_crossing hr.ne' hit trans
  have derivative := (radialProjection_hasDerivAt ρ P D
    (K.analytic u trivial).differentiableAt.hasDerivAt (positive u ucc).ne').deriv
  have projected := independent_projected_tangent_of_rays ρ P chart.1
    (positive u ucc).ne' (positive v hv).ne' derivative rays
  have full := Trefoil.Intrexagon.Availability.projected_knot_hull_interior_nonempty K nonplanar
    ρ P chart.2 ab positive
  have analytic : AnalyticOnNhd ℝ f (Icc a b) :=
    Trefoil.Intrexagon.Availability.projected_knot_analyticOnNhd K ρ P positive
  obtain ⟨pa,pb,total⟩ := radial_weights ρ (positive u ucc) (positive v hv) ht
  have identity := radialProjection_affineCombination ρ P (positive u ucc) (positive v hv) ht
  change radialProjection ρ P D (edge (K.curve u) (K.curve v) t)=_ at identity
  rw [hit,show edge D R r=(1-r) • D+r • R from rfl,
    radialProjection_from_center ρ P hr.ne' positiveR.ne'] at identity
  let β := t*ρ (K.curve v-D)/ρ (edge (K.curve u) (K.curve v) t-D)
  have beta : β∈Ioo (0:ℝ) 1 := ⟨pb,by dsimp [β,edge]; linarith only [pa,total]⟩
  have combo : (1-β) • f u+β • f v=radialProjection ρ P D R := by
    have eq : 1-β=(1-t)*ρ (K.curve u-D)/ρ (edge (K.curve u) (K.curve v) t-D) := by
      dsimp [β,edge]
      linarith only [total]
    rw [eq]
    exact identity.symm
  rw [←combo]
  exact Trefoil.Intrexagon.Availability.transverse_chord_mem_hull_interior full hu hv beta
    (analytic u ucc).differentiableAt projected


/-- Availability is witnessed by two original source points strictly inside
the chosen interval and a proper transverse chord through the open return. -/
def Available (K : AnalyticKnot) (A D : Space) (a b : ℝ) : Prop :=
  ∃u∈Ioo a b, ∃v∈Ioo a b, u<v ∧ ∃t∈Ioo (0:ℝ) 1, ∃r∈Ioo (0:ℝ) 1,
    edge (K.curve u) (K.curve v) t=edge A D r ∧
    LinearIndependent ℝ ![D-A,K.curve v-K.curve u,deriv K.curve u] ∧
    LinearIndependent ℝ ![D-A,K.curve v-K.curve u,deriv K.curve v]

private theorem independent_neg_first {X Y Z : E}
    (ind : LinearIndependent ℝ ![X,Y,Z]) : LinearIndependent ℝ ![-X,Y,Z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have kill := Fintype.linearIndependent_iff.mp ind ![-k 0,k 1,k 2]
    (by simpa [Fin.sum_univ_three,smul_neg,neg_smul] using eq)
  fin_cases i
  · exact neg_eq_zero.mp (kill 0)
  · exact kill 1
  · exact kill 2

/-- A chord witnessing availability from `A` gives interior hull membership
of `A` when the radial center is changed to the terminal point `D`. -/
theorem Available.hull_from_terminal
    {K : AnalyticKnot} (nonplanar : ¬ LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Bijective (fun x => (ρ x,P x)))
    {A D : Space} {a b : ℝ} (ab : a<b)
    (positive : ∀s∈Icc a b, 0<ρ (K.curve s-D))
    (available : Available K A D a b) :
    radialProjection ρ P D A∈interior (convexHull ℝ
      ((fun s => radialProjection ρ P D (K.curve s)) '' Icc a b)) := by
  obtain ⟨u,hu,v,hv,_,t,ht,r,hr,hit,trans,_⟩ := available
  apply hull_interior_of_original_chord K nonplanar ρ P chart ab positive
    hu (Ioo_subset_Icc_self hv) ht (sub_pos.mpr hr.2) (r:=1-r)
  · calc
      edge (K.curve u) (K.curve v) t=edge A D r := hit
      _ = edge D A (1-r) := by unfold edge; module
  · simpa only [neg_sub] using independent_neg_first trans

/-- Two disjoint compact depth ranges admit a strict separating level. -/
theorem compact_depth_separator {f : ℝ → ℝ} (cf : Continuous f)
    {a b c d : ℝ} (ab : a≤b) (cd : c≤d)
    (ordered : ∀u∈Icc a b, ∀v∈Icc c d, f u<f v) :
    ∃σ:ℝ, (∀u∈Icc a b, f u<σ) ∧ (∀v∈Icc c d, σ<f v) := by
  obtain ⟨u,hu,maxU⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) cf.continuousOn
  obtain ⟨v,hv,minV⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr cd) cf.continuousOn
  have gap := ordered u hu v hv
  refine ⟨(f u+f v)/2,?_,?_⟩
  · intro x hx
    have bound : f x≤f u := maxU hx
    linarith
  · intro x hx
    have bound : f v≤f x := minV hx
    linarith

/-- A continuous function strictly below a level on a nonempty compact set
has a strict upper bound still below that level. -/
theorem compact_upper_gap {S : Set ℝ} (compact : IsCompact S) (nonempty : S.Nonempty)
    {f : ℝ → ℝ} (cf : Continuous f) {r : ℝ} (before : ∀s∈S, f s<r) :
    ∃U:ℝ, (∀s∈S, f s<U) ∧ U<r := by
  obtain ⟨u,hu,maxU⟩ := compact.exists_isMaxOn nonempty cf.continuousOn
  have gap := before u hu
  refine ⟨(f u+r)/2,?_,by linarith⟩
  intro x hx
  have bound : f x≤f u := maxU hx
  linarith

/-- Reversing the depth coordinate preserves a full linear chart. -/
theorem reverse_chart (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F)
    (chart : Function.Bijective (fun x => (ρ x,P x))) :
    Function.Bijective (fun x => ((-ρ) x,P x)) := by
  constructor
  · intro x y eq
    apply chart.1
    apply Prod.ext
    · have h := congrArg Prod.fst eq
      exact neg_injective h
    · change P x=P y
      exact congrArg (fun q : ℝ × F => q.2) eq
  · rintro ⟨r,p⟩
    obtain ⟨x,hx⟩ := chart.2 (-r,p)
    refine ⟨x,?_⟩
    apply Prod.ext
    · have h : ρ x=-r := congrArg Prod.fst hx
      change -ρ x=r
      rw [h,neg_neg]
    · change P x=p
      exact congrArg (fun q : ℝ × F => q.2) hx

/-- The point at a smaller positive station is a proper affine combination
of the anchor and the point at a larger station. -/
theorem interpolate_stations {A T Q F₀ : E} {x y : ℝ}
    (hx : 0<x) (hy : 0<y) (yx : y<x)
    (q : Q=(1-x) • A+x • T) (f : F₀=(1-y) • A+y • T) :
    y/x∈Ioo (0:ℝ) 1 ∧ F₀=(1-y/x) • A+(y/x) • Q := by
  refine ⟨⟨div_pos hy hx,(div_lt_one hx).mpr yx⟩,?_⟩
  apply (sub_left_inj (a:=A)).mp
  calc
    F₀-A = y • (T-A) := by rw [f]; module
    _ = (y/x) • (x • (T-A)) := by rw [smul_smul,div_mul_cancel₀ _ hx.ne']
    _ = (y/x) • (Q-A) := by rw [q]; module
    _ = (1-y/x) • A+(y/x) • Q-A := by module

/-- Available intervals cannot have reversed spatial order unless their
original points already supply an intrexagon. -/
theorem hexagon_of_reversed_available
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ)
    {a₀ d₀ a₁ b₁ a₂ b₂ : ℝ}
    (source : a₀≤a₁ ∧ b₁≤a₂ ∧ b₂≤d₀) (span : d₀<a₀+1)
    (positive₁ : ∀s∈Icc a₁ b₁, 0<ρ (K.curve s-K.curve a₀))
    (positive₂ : ∀s∈Icc a₂ b₂, 0<ρ (K.curve s-K.curve a₀))
    (before₁ : ∀s∈Icc a₁ b₁, ρ (K.curve s-K.curve a₀)<ρ (K.curve d₀-K.curve a₀))
    (reversed : ∀u∈Icc a₂ b₂, ∀v∈Icc a₁ b₁,
      ρ (K.curve u-K.curve a₀)<ρ (K.curve v-K.curve a₀))
    (available₁ : Available K (K.curve a₀) (K.curve d₀) a₁ b₁)
    (available₂ : Available K (K.curve a₀) (K.curve d₀) a₂ b₂) :
    HasTrefoilHexagon K := by
  obtain ⟨cm,hcm,cp,hcp,cc,v,hv,c,hc,meetC,_,transC⟩ := available₁
  obtain ⟨bm,hbm,bp,hbp,bb,w,hw,b,hb,meetB,transBm,transBp⟩ := available₂
  have ck : Continuous K.curve := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨σ,low,high⟩ := compact_depth_separator
    (ρ.continuous.comp (ck.sub continuous_const))
    (hbm.1.trans hbm.2).le (hcm.1.trans hcm.2).le reversed
  have cmcc := Ioo_subset_Icc_self hcm
  have cpcc := Ioo_subset_Icc_self hcp
  have bmcc := Ioo_subset_Icc_self hbm
  have bpcc := Ioo_subset_Icc_self hbp
  have pc := chord_depth_between ρ hv
    ⟨high cm cmcc,before₁ cm cmcc⟩ ⟨high cp cpcc,before₁ cp cpcc⟩
  have pb := chord_depth_between ρ hw
    ⟨positive₂ bm bmcc,low bm bmcc⟩ ⟨positive₂ bp bpcc,low bp bpcc⟩
  change ρ (edge (K.curve cm) (K.curve cp) v-K.curve a₀)∈_ at pc
  change ρ (edge (K.curve bm) (K.curve bp) w-K.curve a₀)∈_ at pb
  rw [meetC] at pc
  rw [meetB] at pb
  simp only [edge,depth_affineCombination,sub_self,map_zero,mul_zero,zero_add] at pc pb
  have positiveR := lt_trans (positive₁ cm cmcc) (before₁ cm cmcc)
  have bc : b<c := by nlinarith [lt_trans pb.2 pc.1]
  exact Intrexagon.ReversedChords.hexagon_of_two_reversed_chords K
    ⟨lt_of_le_of_lt source.1 hcm.1,cc,
      lt_of_lt_of_le hcp.2 (source.2.1.trans hbm.1.le),bb,
      lt_of_lt_of_le hbp.2 source.2.2⟩ span hv hw hb.1 bc hc.2
      meetC meetB transC transBm transBp


/-- At a contact-free return, no original point of an interior interval with
strictly intermediate radial depth projects to the terminal direction. -/
theorem regular_return_avoids_projection
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {a b u : ℝ} (regular : ¬contact K a b) (source : u∈Ioo a b)
    (positive : 0<ρ (K.curve u-K.curve a))
    (before : ρ (K.curve u-K.curve a)<ρ (K.curve b-K.curve a)) :
    radialProjection ρ P (K.curve a) (K.curve u) ≠
      radialProjection ρ P (K.curve a) (K.curve b) := by
  intro eq
  have hb := lt_trans positive before
  have ray := ray_eq_of_radialProjection_eq ρ P chart positive.ne' hb.ne' eq
  let z := ρ (K.curve u-K.curve a)/ρ (K.curve b-K.curve a)
  apply regular
  refine ⟨u,source,z,⟨div_pos positive hb,(div_lt_one hb).mpr before⟩,?_⟩
  change K.curve u=(1-z) • K.curve a+z • K.curve b
  calc
    K.curve u=K.curve a+(K.curve u-K.curve a) := by module
    _=K.curve a+z • (K.curve b-K.curve a) := by rw [ray]
    _=_ := by module

/-- Interior hull membership supplies geometric availability at an actual
contact-free return, with original endpoints strictly inside the interval. -/
theorem available_of_hull_at_regular_return
    (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Injective (fun x => (ρ x,P x)))
    {a b l r : ℝ} (lr : l<r) (regular : ¬contact K a b)
    (positive : ∀s∈Icc l r, 0<ρ (K.curve s-K.curve a))
    (before : ∀s∈Icc l r, ρ (K.curve s-K.curve a)<ρ (K.curve b-K.curve a))
    (inside : radialProjection ρ P (K.curve a) (K.curve b)∈interior (convexHull ℝ
      ((fun s => radialProjection ρ P (K.curve a) (K.curve s)) '' Icc l r)))
    (strict : a<l ∧ r<b) :
    Available K (K.curve a) (K.curve b) l r := by
  apply original_chord_from_hull K ρ P chart lr positive before _ inside
  intro s hs
  exact regular_return_avoids_projection K ρ P chart regular
    ⟨strict.1.trans_le hs.1,hs.2.trans_lt strict.2⟩ (positive s hs) (before s hs)


/-- The contact-order conclusion used to protect earlier original arcs.
All interval comparisons are measured in one fixed linear chart. Two
available contacts are ordered in the return direction, and the earlier of
them precedes every contact whose source parameter is later than both. -/
theorem available_contacts_order
    (K : AnalyticKnot) (nonplanar : ¬ LiesInPlane K) (noHexagon : ¬HasTrefoilHexagon K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Bijective (fun x => (ρ x,P x)))
    {a t b : ℝ} (span : b<a+1)
    (S : Set ℝ) (cuts : ℝ → ℝ × ℝ) (x : ℝ → ℝ)
    (positions : ∀p∈S, x p∈Ioo (0:ℝ) 1 ∧
      K.curve p=edge (K.curve a) (K.curve t) (x p))
    (windows : ∀p∈S, a<(cuts p).1 ∧ (cuts p).1<p ∧ p<(cuts p).2 ∧ (cuts p).2<b)
    (sourceOrder : ∀p∈S, ∀q∈S, p<q → (cuts p).2≤(cuts q).1)
    (positive : ∀p∈S, ∀s∈Icc (cuts p).1 (cuts p).2, 0<ρ (K.curve s-K.curve a))
    (before : ∀p∈S, ∀s∈Icc (cuts p).1 (cuts p).2,
      ρ (K.curve s-K.curve a)<ρ (K.curve b-K.curve a))
    (depthOrder : ∀p∈S, ∀q∈S, x p<x q →
      ∀u∈Icc (cuts p).1 (cuts p).2, ∀v∈Icc (cuts q).1 (cuts q).2,
        ρ (K.curve u-K.curve a)<ρ (K.curve v-K.curve a))
    (countable : (Trefoil.Intrexagon.obstructedSecants K b).Countable)
    {i j : ℝ} (hi : i∈S) (hj : j∈S) (ij : i<j)
    (availableI : Available K (K.curve a) (K.curve b) (cuts i).1 (cuts i).2)
    (availableJ : Available K (K.curve a) (K.curve b) (cuts j).1 (cuts j).2) :
    x i<x j ∧ ∀k∈S, j<k → x i<x k := by
  have distinct (p : ℝ) (hp : p∈S) (q : ℝ) (hq : q∈S) (pq : p<q) : x p≠x q := by
    intro same
    have wp := windows p hp
    have wq := windows q hq
    have ne := Trefoil.OneHole.Extraction.curve_distinct_short K pq
      (show q<p+1 by linarith [wp.1,wp.2.1,wq.2.2.1,wq.2.2.2])
    apply ne
    rw [(positions q hq).2,(positions p hp).2,same]
  have wi := windows i hi
  have wj := windows j hj
  have abi := wi.2.1.trans wi.2.2.1
  have abj := wj.2.1.trans wj.2.2.1
  have qi : i∈Icc (cuts i).1 (cuts i).2 := ⟨wi.2.1.le,wi.2.2.1.le⟩
  have qj : j∈Icc (cuts j).1 (cuts j).2 := ⟨wj.2.1.le,wj.2.2.1.le⟩
  have first : x i<x j := by
    by_contra bad
    have reversed : x j<x i := lt_of_le_of_ne (le_of_not_gt bad) (distinct i hi j hj ij).symm
    apply noHexagon
    exact hexagon_of_reversed_available K ρ
      ⟨wi.1.le,sourceOrder i hi j hj ij,wj.2.2.2.le⟩ span
      (positive i hi) (positive j hj) (before i hi)
      (depthOrder j hj i hi reversed) availableI availableJ
  refine ⟨first,?_⟩
  intro k hk jk
  by_contra bad
  have smaller : x k<x i :=
    lt_of_le_of_ne (le_of_not_gt bad) (distinct i hi k hk (ij.trans jk)).symm
  have smallerJ := smaller.trans first
  have wk := windows k hk
  have qk : k∈Icc (cuts k).1 (cuts k).2 := ⟨wk.2.1.le,wk.2.2.1.le⟩
  have ck : Continuous K.curve := (K.analytic.contDiff (n:=1)).continuous
  have rev (s : ℝ) : (-ρ) (K.curve s-K.curve b)=
      ρ (K.curve b-K.curve a)-ρ (K.curve s-K.curve a) := by
    simp only [neg_apply,map_sub]
    ring
  have positiveI : ∀s∈Icc (cuts i).1 (cuts i).2, 0<(-ρ) (K.curve s-K.curve b) := by
    intro s hs
    rw [rev]
    exact sub_pos.mpr (before i hi s hs)
  have positiveJ : ∀s∈Icc (cuts j).1 (cuts j).2, 0<(-ρ) (K.curve s-K.curve b) := by
    intro s hs
    rw [rev]
    exact sub_pos.mpr (before j hj s hs)
  have positiveA : 0<(-ρ) (K.curve a-K.curve b) := by
    rw [rev,sub_self,map_zero,sub_zero]
    exact lt_trans (positive i hi i qi) (before i hi i qi)
  have beforeI : ∀s∈Icc (cuts i).1 (cuts i).2,
      (-ρ) (K.curve s-K.curve b)<(-ρ) (K.curve k-K.curve b) := by
    intro s hs
    rw [rev,rev]
    exact sub_lt_sub_left (depthOrder k hk i hi smaller k qk s hs) _
  have beforeJ : ∀s∈Icc (cuts j).1 (cuts j).2,
      (-ρ) (K.curve s-K.curve b)<(-ρ) (K.curve k-K.curve b) := by
    intro s hs
    rw [rev,rev]
    exact sub_lt_sub_left (depthOrder k hk j hj smallerJ k qk s hs) _
  have revOrder : ∀u∈Icc (cuts j).1 (cuts j).2, ∀v∈Icc (cuts i).1 (cuts i).2,
      (-ρ) (K.curve u-K.curve b)<(-ρ) (K.curve v-K.curve b) := by
    intro u hu v hv
    rw [rev,rev]
    exact sub_lt_sub_left (depthOrder i hi j hj first v hv u hu) _
  have cf : Continuous (fun s => (-ρ) (K.curve s-K.curve b)) :=
    (-ρ).continuous.comp (ck.sub continuous_const)
  obtain ⟨σ,depthJ,depthI⟩ := compact_depth_separator cf abj.le abi.le revOrder
  have nonempty : (Icc (cuts i).1 (cuts i).2 ∪ Icc (cuts j).1 (cuts j).2).Nonempty :=
    ⟨i,Or.inl qi⟩
  have bound : ∀s∈Icc (cuts i).1 (cuts i).2 ∪ Icc (cuts j).1 (cuts j).2,
      (-ρ) (K.curve s-K.curve b)<(-ρ) (K.curve k-K.curve b) := by
    intro s hs
    exact hs.elim (beforeI s) (beforeJ s)
  obtain ⟨U,upper,beyond⟩ := compact_upper_gap
    (isCompact_Icc.union isCompact_Icc) nonempty cf bound
  obtain ⟨ht₁,eq₁⟩ := interpolate_stations
    (positions i hi).1.1 (positions k hk).1.1 smaller (positions i hi).2 (positions k hk).2
  obtain ⟨ht₂,eq₂⟩ := interpolate_stations
    (positions j hj).1.1 (positions k hk).1.1 smallerJ (positions j hj).2 (positions k hk).2
  have reverseChart := reverse_chart ρ P chart
  have hullI := Available.hull_from_terminal nonplanar (-ρ) P reverseChart abi positiveI availableI
  have hullJ := Available.hull_from_terminal nonplanar (-ρ) P reverseChart abj positiveJ availableJ
  apply noHexagon
  apply hexagon_after_changing_return K (-ρ) P reverseChart.1 countable abi abj
    (d:=b) (f:=k) (A:=K.curve a) (q₁:=i) (q₂:=j) (σ:=σ) (U:=U)
  · refine ⟨?_,sourceOrder i hi j hj ij,?_,wk.2.2.1.trans wk.2.2.2⟩
    · linarith [wi.1]
    · exact (sourceOrder j hj k hk jk).trans_lt wk.2.1
  · exact positiveA
  · exact positiveI
  · exact positiveJ
  · exact fun s hs => upper s (Or.inl hs)
  · exact fun s hs => upper s (Or.inr hs)
  · exact beyond
  · exact depthI
  · exact depthJ
  · exact qi
  · exact qj
  · exact ht₁
  · exact ht₂
  · exact eq₁
  · exact eq₂
  · exact hullI
  · exact hullJ


/-- Geometric availability gives interior hull membership in the original
radial chart as well as in the chart from the other return endpoint. -/
theorem Available.hull_from_anchor
    {K : AnalyticKnot} (nonplanar : ¬ LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Bijective (fun x => (ρ x,P x)))
    {A D : Space} {a b : ℝ} (ab : a<b)
    (positive : ∀s∈Icc a b, 0<ρ (K.curve s-A))
    (available : Available K A D a b) :
    radialProjection ρ P A D∈interior (convexHull ℝ
      ((fun s => radialProjection ρ P A (K.curve s)) '' Icc a b)) := by
  obtain ⟨u,hu,v,hv,_,t,ht,r,hr,hit,trans,_⟩ := available
  exact hull_interior_of_original_chord K nonplanar ρ P chart ab positive
    hu (Ioo_subset_Icc_self hv) ht hr.1 hit trans

/-- The complete original-arc availability criterion at an actual regular
return. Both directions retain the original source interval. -/
theorem available_iff_hull_at_regular_return
    (K : AnalyticKnot) (nonplanar : ¬ LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Bijective (fun x => (ρ x,P x)))
    {a b l r : ℝ} (lr : l<r) (regular : ¬contact K a b)
    (positive : ∀s∈Icc l r, 0<ρ (K.curve s-K.curve a))
    (before : ∀s∈Icc l r, ρ (K.curve s-K.curve a)<ρ (K.curve b-K.curve a))
    (strict : a<l ∧ r<b) :
    Available K (K.curve a) (K.curve b) l r ↔
      radialProjection ρ P (K.curve a) (K.curve b)∈interior (convexHull ℝ
        ((fun s => radialProjection ρ P (K.curve a) (K.curve s)) '' Icc l r)) := by
  exact ⟨Available.hull_from_anchor nonplanar ρ P chart lr positive,
    fun inside => available_of_hull_at_regular_return K ρ P chart.1 lr regular
      positive before inside strict⟩

end
end Intrexagon.ContactOrder
