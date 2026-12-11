import TrexagonCompat
import Trefoil.Initial

namespace Trefoil.Cap
open Set
open scoped Topology

private noncomputable def off (i j : Fin 3) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

noncomputable def skew (i j : Fin 3) (r : ℝ) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space + r • off i j

theorem skew_apply (i j k : Fin 3) (r : ℝ) (x : Space) :
    skew i j r x k = x k + r*(x j * (if i=k then 1 else 0)) := by
  by_cases h : i=k <;> simp [h,Ne.symm,skew,off,PiLp.single_apply,EuclideanSpace.proj]

private theorem undo (i j : Fin 3) (ne : i≠j) (r : ℝ) (x : Space) :
    skew i j (-r) (skew i j r x) = x := by
  ext k; by_cases h : i=k
  · subst k; simp [skew_apply,ne]
  · simp [skew_apply,ne,h]

theorem skew_inj (i j : Fin 3) (ne : i≠j) (r : ℝ) : Function.Injective (skew i j r) :=
  Function.LeftInverse.injective (undo i j ne r)

theorem skew_motion (i j : Fin 3) (ne : i≠j) (r : ℝ) (S : Set Space) :
    AmbientIsotopic S ((skew i j r) '' S) := by
  have cont (g : Time → ℝ) (hg : Continuous g) :
      Continuous (fun z : Time × Space => skew i j (g z.1) z.2) := by
    change Continuous (fun z : Time × Space => z.2 + g z.1 • off i j z.2)
    fun_prop
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := skew i j (t.val*r)
    invFun := skew i j (-(t.val*r))
    left_inv := undo i j ne _
    right_inv := by intro x; simpa using! undo i j ne (-(t.val*r)) x
    continuous_toFun := (skew ..).continuous
    continuous_invFun := (skew ..).continuous }
  refine ⟨H,cont (fun t => t.val*r) (by fun_prop),cont (fun t => -(t.val*r)) (by fun_prop),?_,?_⟩
  · intro x; change skew i j (0*r) x = x; simp [skew]
  · change (skew i j (1*r)) '' S = _; simp

noncomputable def reframe (K : AnalyticKnot) (i j : Fin 3) (ne : i≠j) (r : ℝ) : AnalyticKnot where
  curve := (skew i j r) ∘ K.curve
  periodic := fun t => congrArg (skew i j r) (K.periodic t)
  analytic := fun t _ => ((skew i j r).analyticAt _).comp (K.analytic t trivial)
  regular := fun t => by
    rw [((skew i j r).hasFDerivAt.comp_hasDerivAt t (K.analytic t trivial).differentiableAt.hasDerivAt).deriv]
    exact fun h => K.regular t (skew_inj i j ne r (h.trans (map_zero _).symm))
  embedded := fun a ha b hb eq => K.embedded ha hb (skew_inj i j ne r eq)

def starts (K : AnalyticKnot) (a : ℝ) : Prop :=
  ∃ b>a, ∀ t ∈ Ioo a b, t ∈ regularTimes K a True

theorem undo_frame (K : AnalyticKnot) (a : ℝ) (i j : Fin 3) (ne : i≠j) (r : ℝ)
    (h : starts (reframe K i j ne r) a) : starts K a := by
  obtain ⟨b,ab,H⟩ := h
  refine ⟨b,ab,?_⟩
  intro t ht
  obtain ⟨time,regular,top⟩ := H t ht
  let T := skew i j r
  have line (x y : Space) (s : ℝ) : T (edge x y s) = edge (T x) (T y) s := by simp [edge]
  have image : T '' shortcut K a t = shortcut (reframe K i j ne r) a t := by
    simp only [shortcut,image_union,image_image,reframe,Function.comp_def,line,T]
  refine ⟨time,?_,iff_true_intro (AmbientIsotopic.trans ((image ▸ skew_motion i j ne r (shortcut K a t)) :
    AmbientIsotopic _ _) (top.mpr trivial))⟩
  rintro ⟨u,hu,s,hs,eq⟩
  exact regular ⟨u,hu,s,hs,(congrArg T eq).trans (line _ _ _)⟩

theorem frame_velocity (K : AnalyticKnot) (i j : Fin 3) (ne : i≠j) (r t : ℝ) :
    deriv (reframe K i j ne r).curve t = skew i j r (deriv K.curve t) :=
  ((skew i j r).hasFDerivAt.comp_hasDerivAt t (K.analytic t trivial).differentiableAt.hasDerivAt).deriv

theorem coordinate_velocity (K : AnalyticKnot) (i : Fin 3) (a : ℝ) :
    deriv (fun s => K.curve s i) a = deriv K.curve a i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt a (K.analytic a trivial).differentiableAt.hasDerivAt).deriv

end Trefoil.Cap
