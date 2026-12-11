import TrexagonCompat
import Trefoil.ArcReplacement
import GoodPlaneExtraction
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Relative restoration of a spectator cut

A source arc supported by a halfspace can be interpolated to its chord
without meeting a return in the boundary plane, provided the chord has an
endpoint strictly inside the halfspace.  Goodness of the cutting plane
supplies that strict endpoint condition.  The existing relative fiber motion
then extends the interpolation to an ambient isotopy fixing a neighborhood
of the return.  No regularity assumption is imposed at remote joins.
-/

namespace Trefoil.Intrexagon.RelativeGraph
open Set Metric Filter
open scoped Topology
open OneHole.Extraction

private theorem independent_three {N : Space →L[ℝ] ℝ} {x y z : Space}
    (nx : N x ≠ 0) (ny : N y = 0) (nz : N z = 0)
    (ind : LinearIndependent ℝ ![y,z]) : LinearIndependent ℝ ![x,y,z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  simp only [Fin.sum_univ_three] at eq
  change k 0 • x + k 1 • y + k 2 • z = 0 at eq
  have tests := congrArg N eq
  simp only [map_add,map_smul,ny,nz,add_zero,map_zero,
    smul_eq_mul,mul_zero] at tests
  have kz := (mul_eq_zero.mp tests).resolve_right nx
  rw [kz,zero_smul,zero_add] at eq
  have all := Fintype.linearIndependent_iff.mp ind ![k 1,k 2]
    (by simpa [Fin.sum_univ_two] using eq)
  fin_cases i
  · exact kz
  · exact all 0
  · exact all 1

/-- A good cutting plane through an anchor and two interior source points
cannot have both endpoints on a supporting plane through that anchor. -/
theorem good_cut_strict_endpoint {K : AnalyticKnot} (G : GoodCut K)
    {a l r c d level : ℝ} (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onA : G.normal (K.curve a) = G.level)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (distinctL : K.curve l ≠ K.curve a)
    (distinctR : K.curve r ≠ K.curve a)
    (distinctLR : K.curve r ≠ K.curve l)
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (anchor : H (K.curve a) = level)
    (side : ∀ u ∈ Ioo c d, level ≤ H (K.curve u)) :
    level < H (K.curve l) ∨ level < H (K.curve r) := by
  by_contra neg
  have atL : H (K.curve l) = level := le_antisymm
    (le_of_not_gt (fun h => neg (Or.inl h))) (side l hl)
  have atR : H (K.curve r) = level := le_antisymm
    (le_of_not_gt (fun h => neg (Or.inr h))) (side r hr)
  have localMin : IsLocalMin (fun u => H (K.curve u)) l := by
    filter_upwards [isOpen_Ioo.mem_nhds hl] with u hu
    simpa only [atL] using side u hu
  have velocity : H (deriv K.curve l) = 0 := localMin.hasDerivAt_eq_zero
    (H.hasFDerivAt.comp_hasDerivAt l (K.analytic l trivial).differentiableAt.hasDerivAt)
  let v : Fin 3 → Space := ![deriv K.curve l,K.curve l-K.curve a,K.curve r-K.curve a]
  have ind : LinearIndependent ℝ v := independent_three (G.transverse l onL)
    (by simp [onL,onA]) (by simp [onR,onA])
    (G.noThree a l r onA onL onR distinctL distinctR distinctLR)
  have zero (j : Fin 3) : H (v j) = 0 := by
    fin_cases j
    · exact velocity
    · simp [v,atL,anchor]
    · simp [v,atR,anchor]
  have kernel : Submodule.span ℝ (range v) ≤ LinearMap.ker H.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact zero j)
  have full : Submodule.span ℝ (range v) = ⊤ := ind.span_eq_top_of_card_eq_finrank
    (by simp)
  rw [full] at kernel
  exact nonzero (ContinuousLinearMap.ext (fun x =>
    kernel (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ Space))))

/-- The whole graph interpolation misses a return in the supporting plane.
Only the original arc, not an arc closed by an auxiliary chord, occurs here. -/
theorem graphChordTrack_disjoint_of_halfspace (f : ℝ → Space) {a b level : ℝ}
    (ab : a < b) (p : Space →L[ℝ] ℝ)
    (mono : StrictMonoOn (p ∘ f) (Icc a b)) (H : Space →L[ℝ] ℝ)
    (side : ∀ u ∈ Icc a b, level ≤ H (f u))
    (strict : level < H (f a) ∨ level < H (f b))
    {R : Set Space} (inPlane : ∀ x ∈ R, H x = level)
    (original : Disjoint (f '' Icc a b) R) :
    Disjoint (Cap.graphChordTrack f p a b) R := by
  have aI : a ∈ Icc a b := left_mem_Icc.mpr ab.le
  have bI : b ∈ Icc a b := right_mem_Icc.mpr ab.le
  have height : p (f a) < p (f b) := mono aI bI ab
  have width : 0 < p (f b)-p (f a) := sub_pos.mpr height
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩ hit
  dsimp only at hu ht hit
  have avoids (x : ℝ) (hx : x ∈ Icc a b) : f x ∉ R :=
    fun h => Set.disjoint_left.mp original ⟨x,hx,rfl⟩ h
  by_cases ua : u = a
  · subst u
    apply avoids a aI
    simpa [edge,←add_smul] using hit
  by_cases ub : u = b
  · subst u
    have simpl : edge (f b) (edge (f a) (f b)
        ((p (f b)-p (f a))/(p (f b)-p (f a)))) t = f b := by
      simp [edge,width.ne',←add_smul]
    rw [simpl] at hit
    exact avoids b bI hit
  let q := (p (f u)-p (f a))/(p (f b)-p (f a))
  have qp : 0 < q := div_pos (sub_pos.mpr
    (mono aI hu (lt_of_le_of_ne hu.1 (Ne.symm ua)))) width
  have q1 : q < 1 := (div_lt_one width).mpr (sub_lt_sub_right
    (mono hu bI (lt_of_le_of_ne hu.2 ub)) _)
  have chord : level < H (edge (f a) (f b) q) := by
    simp only [edge,map_add,map_smul,smul_eq_mul]
    rcases strict with sa | sb
    · nlinarith [mul_pos (sub_pos.mpr q1) (sub_pos.mpr sa),
        mul_nonneg qp.le (sub_nonneg.mpr (side b bI))]
    · nlinarith [mul_pos qp (sub_pos.mpr sb),
        mul_nonneg (sub_nonneg.mpr q1.le) (sub_nonneg.mpr (side a aI))]
  by_cases tz : t = 0
  · subst t
    simp only [edge,sub_zero,one_smul,zero_smul,add_zero] at hit
    exact avoids u hu hit
  have tp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm tz)
  have above : level < H (edge (f u) (edge (f a) (f b) q) t) := by
    simp only [edge,map_add,map_smul,smul_eq_mul] at chord ⊢
    nlinarith [mul_pos tp (sub_pos.mpr chord),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (side u hu))]
  exact (ne_of_gt above) (inPlane _ hit)

/-- Relative restoration with a uniform fixed neighborhood of the return.
All nearby return strands inside this neighborhood are fixed by the same
ambient isotopy, so the two nearby resolutions can use the same motion. -/
theorem restore_halfspace_cut (f : ℝ → Space) (cf : Continuous f)
    {a b level : ℝ} (ab : a < b) (p : Space →L[ℝ] ℝ)
    (mono : StrictMonoOn (p ∘ f) (Icc a b)) (H : Space →L[ℝ] ℝ)
    (side : ∀ u ∈ Icc a b, level ≤ H (f u))
    (strict : level < H (f a) ∨ level < H (f b))
    {R : Set Space} (closed : IsClosed R) (inPlane : ∀ x ∈ R, H x = level)
    (original : Disjoint (f '' Icc a b) R)
    (o : Space) (ρ : ℝ) (pos : 0 < ρ)
    (near : ∀ u ∈ Icc a b, f u ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∃ J : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => J z.1 z.2) ∧
      Continuous (fun z : Time × Space => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧
      (∀ t x, (2*ρ ≤ dist x o ∨ p x ≤ p (f a) ∨ p (f b) ≤ p x) ∨
        x ∈ cthickening δ R → J t x = x) ∧
      J 1 '' (f '' Icc a b) = edge (f a) (f b) '' Icc 0 1 := by
  have compact : IsCompact (Cap.graphChordTrack f p a b) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold edge; fun_prop)
  have apart := graphChordTrack_disjoint_of_halfspace f ab p mono H side strict inPlane original
  obtain ⟨δ,dp,clear⟩ := apart.exists_cthickenings compact closed
  obtain ⟨J,cj,ij,start,fix,image,_⟩ := Cap.replace_graph_marked_off_track
    f cf ab p mono o ρ pos near (T := cthickening δ R)
    isClosed_cthickening (clear.mono_left (self_subset_cthickening _))
  exact ⟨δ,dp,J,cj,ij,start,fix,image⟩

/-- Restoring the chord to the original source arc preserves the ambient
isotopy class, relative to the whole retained trace and the return.  The
quantifier over the retained trace also covers both nearby resolutions. -/
theorem restore_halfspace_cut_relative (f : ℝ → Space) (cf : Continuous f)
    {a b level : ℝ} (ab : a < b) (p : Space →L[ℝ] ℝ)
    (mono : StrictMonoOn (p ∘ f) (Icc a b)) (H : Space →L[ℝ] ℝ)
    (side : ∀ u ∈ Icc a b, level ≤ H (f u))
    (strict : level < H (f a) ∨ level < H (f b))
    {R : Set Space} (closed : IsClosed R) (inPlane : ∀ x ∈ R, H x = level)
    (original : Disjoint (f '' Icc a b) R)
    (o : Space) (ρ : ℝ) (pos : 0 < ρ)
    (near : ∀ u ∈ Icc a b, f u ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∀ S : Set Space,
      (∀ x ∈ S, (2*ρ ≤ dist x o ∨ p x ≤ p (f a) ∨ p (f b) ≤ p x) ∨
        x ∈ cthickening δ R) →
      AmbientIsotopicFixing (S ∪ R)
        (S ∪ edge (f a) (f b) '' Icc 0 1) (S ∪ f '' Icc a b) := by
  obtain ⟨δ,dp,J,cj,ij,start,fix,image⟩ :=
    restore_halfspace_cut f cf ab p mono H side strict closed inPlane original o ρ pos near
  have inverseFixed (t : Time) (x : Space)
      (safe : (2*ρ ≤ dist x o ∨ p x ≤ p (f a) ∨ p (f b) ≤ p x) ∨
        x ∈ cthickening δ R) : (J t).symm x = x := by
    apply (J t).injective
    simpa only [Homeomorph.apply_symm_apply] using (fix t x safe).symm
  refine ⟨δ,dp,?_⟩
  intro S safe
  refine ⟨fun t => (J t).symm,ij,cj,?_,?_,?_⟩
  · intro x
    apply (J 0).injective
    simpa only [Homeomorph.apply_symm_apply] using (start x).symm
  · intro t x hx
    apply inverseFixed
    rcases hx with hx | hx
    · exact safe x hx
    · exact Or.inr (self_subset_cthickening R hx)
  · have fixedS : (J 1).symm '' S = S := by
      calc
        _ = id '' S := image_congr (fun x hx => inverseFixed 1 x (safe x hx))
        _ = S := image_id _
    change (J 1).symm '' (S ∪ edge (f a) (f b) '' Icc 0 1) = _
    rw [image_union,fixedS,←image,image_image]
    simp

end Trefoil.Intrexagon.RelativeGraph
