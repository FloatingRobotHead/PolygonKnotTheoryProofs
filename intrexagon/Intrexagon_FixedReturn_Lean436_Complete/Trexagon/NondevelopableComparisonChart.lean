import TrexagonCompat
import NondevelopableComparisonProjection
import Trefoil.CrossingModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem source_longitudinal_section (x y : ℝ → ℝ) {j p l : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y)
    (xj : x j=p) (yj : y j=0) (dyj : deriv y j=l) (ln : l≠0) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (∀ v, e v=x v+((1-deriv x j)/l)*y v) ∧
      j∈e.source ∧ p∈e.target ∧ e.symm p=j ∧ HasStrictDerivAt e.symm 1 p := by
  let m := (1-deriv x j)/l
  let T (v : ℝ) := x v+m*y v
  have dT : HasStrictDerivAt T 1 j := by
    have dx := cx.contDiffAt.hasStrictDerivAt_deriv (x:=j) (by norm_num)
    have dy := cy.contDiffAt.hasStrictDerivAt_deriv (x:=j) (by norm_num)
    convert! dx.add (dy.const_mul m) using 1
    rw [dyj]
    dsimp [m]
    field_simp <;> ring
  have tj : T j=p := by simp [T,xj,yj]
  let dF := dT.hasStrictFDerivAt_equiv one_ne_zero
  let e := dF.toOpenPartialHomeomorph T
  have js : j∈e.source := dF.mem_toOpenPartialHomeomorph_source
  have pt : p∈e.target := tj ▸ e.map_source js
  have ej : e.symm p=j := by rw [←tj]; exact e.left_inv js
  refine ⟨e,fun _ => rfl,js,pt,ej,?_⟩
  simpa [e,dF,HasStrictDerivAt.localInverse,HasStrictFDerivAt.localInverse,tj] using! dT.to_localInverse one_ne_zero

theorem two_sided_derivative_sign {f : ℝ → ℝ} {c : ℝ}
    (zero : f 0=0) (positive : 0<c) (df : HasDerivAt f c 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), s≠0 → 0<s*f s := by
  have lim := hasDerivAt_iff_tendsto_slope.mp df
  have ev := lim.eventually ((isOpen_Ioi (a := (0:ℝ))).mem_nhds positive)
  filter_upwards [eventually_nhdsWithin_iff.mp ev] with s hs sn
  have good := hs sn
  simp only [slope,vsub_eq_sub,sub_zero,smul_eq_mul,zero] at good
  have ss : 0<s^2 := sq_pos_of_ne_zero sn
  have cancel : s^2*(s⁻¹*f s)=s*f s := by field_simp <;> ring
  rw [←cancel]
  exact mul_pos ss good

def comparisonScreen (l d p y z : ℝ) : ℂ :=
  (l*y : ℝ) + Complex.I*(d*(z-p*y) : ℝ)

@[simp] theorem comparisonScreen_re (l d p y z : ℝ) :
    (comparisonScreen l d p y z).re=l*y := by simp [comparisonScreen]

@[simp] theorem comparisonScreen_im (l d p y z : ℝ) :
    (comparisonScreen l d p y z).im=d*(z-p*y) := by simp [comparisonScreen]

def sourceGraph (y z : ℝ → ℝ) (cy : Continuous y) (cz : Continuous z)
    (l d p : ℝ) (s : C(Time,ℝ)) : C(Time,ℂ) :=
  ⟨fun v => comparisonScreen l d p (y (s v)) (z (s v)),by
    dsimp [comparisonScreen]
    fun_prop⟩

def chordGraph (Ay Az By Bz l d p : ℝ) (f : C(Time,ℝ)) : C(Time,ℂ) :=
  ⟨fun v => comparisonScreen l d p ((1-f v)*Ay+f v*By) ((1-f v)*Az+f v*Bz),by
    dsimp [comparisonScreen]
    fun_prop⟩

end
end Trefoil.Nondevelopable
