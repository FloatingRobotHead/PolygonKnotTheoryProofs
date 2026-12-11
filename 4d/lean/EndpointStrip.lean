import ChosenArc
import KnotRemanence.DescendingTransverseGerms
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace KnotRemanence.Oriented.EdgeStrip
open Set Filter Topology
open scoped ContDiff
noncomputable section

abbrev Plane := ProjectionPlane

def turn (u : Plane) : Plane := (-u.2,u.1)
def sq (u : Plane) := u.1^2+u.2^2
def tang (u v : Plane) := (u.1*v.1+u.2*v.2)/sq u
def side (u v : Plane) := pullPlaneDet u v/sq u

private theorem sq_pos {u : Plane} (h : u ≠ 0) : 0 < sq u := by
  by_contra! lo
  apply h
  ext
  · change u.1 = 0
    unfold sq at lo; nlinarith [sq_nonneg u.1,sq_nonneg u.2]
  · change u.2 = 0
    unfold sq at lo; nlinarith [sq_nonneg u.1,sq_nonneg u.2]

private theorem reconstruct {u : Plane} (v : Plane) (h : u ≠ 0) :
    tang u v • u + side u v • turn u = v := by
  have ne := (sq_pos h).ne'
  ext <;> simp [tang,side,turn,pullPlaneDet,Prod.smul_fst,Prod.smul_snd] <;>
    field_simp <;> unfold sq <;> ring

private theorem det_frame (u : Plane) (a b : ℝ) :
    pullPlaneDet u (a • u + b • turn u) = b*sq u := by
  simp [pullPlaneDet,turn,sq]; ring

def blend (a b t : ℝ) := (1-t)*a+t*b

def field (f : ℝ → Plane) (a b : ℝ) (u v : Plane) (x : ℝ) : Plane :=
  let t := (x-a)/(b-a)
  let w := deriv f x
  blend (tang (deriv f a) u) (tang (deriv f b) v) t • w +
    blend (side (deriv f a) u) (side (deriv f b) v) t • turn w

private theorem field_at_left (f : ℝ → Plane) {a b : ℝ} (u v : Plane) (reg : deriv f a ≠ 0) :
    field f a b u v a = u := by simpa [field,blend] using reconstruct u reg
private theorem field_at_right (f : ℝ → Plane) {a b : ℝ} (u v : Plane) (hab : a < b) (reg : deriv f b ≠ 0) :
    field f a b u v b = v := by
  simpa [field,blend,sub_ne_zero.mpr hab.ne'] using reconstruct v reg

theorem field_det {f : ℝ → Plane} {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (reg : ∀ x ∈ Icc a b, deriv f x ≠ 0) {u v : Plane}
    (sides : 0 < pullPlaneDet (deriv f a) u * pullPlaneDet (deriv f b) v) :
    pullPlaneDet (deriv f x) (field f a b u v x) ≠ 0 := by
  let A := side (deriv f a) u
  let B := side (deriv f b) v
  let w := (x-a)/(b-a)
  have ha := sq_pos (reg a (left_mem_Icc.mpr hab.le))
  have hb := sq_pos (reg b (right_mem_Icc.mpr hab.le))
  have pos : 0 < A*B := by
    simpa [A,B,side,div_mul_div_comm] using div_pos sides (mul_pos ha hb)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have hw' : w ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  have convex {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < blend p q w := by
    unfold blend
    rcases hw.eq_or_lt with h|h
    · rw [←h]; simpa using hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw') hp.le) (mul_pos h hq)
  have nz : blend A B w ≠ 0 := by
    rcases (mul_pos_iff.mp pos) with h|h
    · exact (convex h.1 h.2).ne'
    · have h' := convex (neg_pos.mpr h.1) (neg_pos.mpr h.2)
      unfold blend at h' ⊢; linarith
  exact (det_frame _ _ _).trans_ne (mul_ne_zero nz (sq_pos (reg _ hx)).ne')

/-- Endpoint nonlinear corrections have zero derivative at the strip's axis.
They allow both transverse fibers to agree with their actual parametrized germs. -/
def remainder (g : ℝ → Plane) (u : ℝ) := g u - g 0 - u • deriv g 0

def map (f g h : ℝ → Plane) (a b : ℝ) (p : Plane) : Plane :=
  let t := (p.1-a)/(b-a)
  f p.1 + p.2 • field f a b (deriv g 0) (deriv h 0) p.1 +
    (1-t) • remainder g p.2 + t • remainder h p.2

theorem axis (f g h : ℝ → Plane) (a b x : ℝ) : map f g h a b (x,0) = f x := by
  simp [map,remainder]

theorem left_fiber {f g h : ℝ → Plane} {a b : ℝ} (reg : deriv f a ≠ 0)
    (at0 : f a = g 0) (u : ℝ) : map f g h a b (a,u) = g u := by
  simp [map,field_at_left _ _ _ reg,remainder,at0]

theorem right_fiber {f g h : ℝ → Plane} {a b : ℝ} (hab : a<b) (reg : deriv f b ≠ 0)
    (at0 : f b = h 0) (u : ℝ) : map f g h a b (b,u) = h u := by
  simp [map,sub_ne_zero.mpr hab.ne',field_at_right _ _ _ hab reg,remainder,at0]

theorem smooth {f g h : ℝ → Plane} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (a b : ℝ) : ContDiff ℝ ∞ (map f g h a b) := by
  have df : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have rot : ContDiff ℝ ∞ turn := by unfold turn; fun_prop
  unfold map field blend remainder
  dsimp only
  fun_prop

private theorem transverse_deriv {f g h : ℝ → Plane} (hg : DifferentiableAt ℝ g 0)
    (hh : DifferentiableAt ℝ h 0) (a b x : ℝ) :
    HasDerivAt (fun u => map f g h a b (x,u)) (field f a b (deriv g 0) (deriv h 0) x) 0 := by
  have rd {j : ℝ → Plane} (hj : DifferentiableAt ℝ j 0) : HasDerivAt (remainder j) 0 0 := by
    convert (hj.hasDerivAt.sub_const (j 0)).sub ((hasDerivAt_id (0:ℝ)).smul_const (deriv j 0)) using 1
    · rfl
    · simp
  unfold map
  convert ((((hasDerivAt_const (0:ℝ) (f x)).add ((hasDerivAt_id (0:ℝ)).smul_const (field f a b (deriv g 0) (deriv h 0) x))).add
    ((rd hg).const_smul (1-(x-a)/(b-a)))).add ((rd hh).const_smul ((x-a)/(b-a)))) using 1
  · rfl
  · simp

theorem derivative_frame {f g h : ℝ → Plane} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (reg : ∀ s ∈ Icc a b, deriv f s ≠ 0)
    (sides : 0 < pullPlaneDet (deriv f a) (deriv g 0) * pullPlaneDet (deriv f b) (deriv h 0)) :
    let L := crossingTangentFrame (deriv f x) (field f a b (deriv g 0) (deriv h 0) x) (field_det hab hx reg sides)
    HasStrictFDerivAt (map f g h a b) (L : Plane →L[ℝ] Plane) (x,0) := by
  let F := map f g h a b
  have hs : ContDiff ℝ ∞ F := smooth hf hg hh a b
  have dF := ((hs.differentiable (by simp)).differentiableAt (x := (x,0))).hasFDerivAt
  have h1 : fderiv ℝ F (x,0) (1,0) = deriv f x := by
    have q := dF.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0:ℝ)))
    have same : HasDerivAt (fun t => F (t,0)) (deriv f x) x := by
      simpa only [F,axis] using (hf.differentiable (by simp) x).hasDerivAt
    exact q.unique same
  have h2 : fderiv ℝ F (x,0) (0,1) = field f a b (deriv g 0) (deriv h 0) x := by
    have q := dF.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id (0:ℝ)))
    exact q.unique (transverse_deriv (hg.differentiable (by simp) _) (hh.differentiable (by simp) _) a b x)
  apply (hs.contDiffAt.hasStrictFDerivAt dF (by simp)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  have decomp : p = p.1 • ((1,0):Plane) + p.2 • ((0,1):Plane) := by ext <;> simp
  conv_lhs => arg 2; rw [decomp]
  rw [map_add,map_smul,map_smul,h1,h2]
  ext <;> simp [crossingTangentFrame]

end
end KnotRemanence.Oriented.EdgeStrip
