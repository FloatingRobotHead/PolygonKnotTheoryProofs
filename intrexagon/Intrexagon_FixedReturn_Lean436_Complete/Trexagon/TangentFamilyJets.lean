import TrexagonCompat
import Trefoil.TangentRulingJets

namespace Trefoil
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem tangent_family_transverse_jets (K : AnalyticKnot) {a b u : ℝ}
    (F : TangentJetFrame K b) {f g c : ℝ → ℝ}
    (af : AnalyticAt ℝ f a) (ag : AnalyticAt ℝ g a) (ac : AnalyticAt ℝ c a)
    (fu : f a=u) (gb : g a=b)
    (inc : ∀ᶠ s in 𝓝 a,
      K.curve (f s)=K.curve (g s)+c s • deriv K.curve (g s)) :
    deriv f a * F.frame (deriv K.curve u) 1=c a*deriv g a ∧
    deriv f a * F.frame (deriv K.curve u) 2=0 ∧
    deriv (deriv f) a * F.frame (deriv K.curve u) 2 +
      (deriv f a)^2 * F.frame (deriv (deriv K.curve) u) 2=
      c a*(deriv g a)^2 := by
  let V := deriv K.curve
  let W := deriv V
  let J := deriv W
  have incidence : (fun s => K.curve (f s))=ᶠ[𝓝 a]
      (fun s => K.curve (g s)+c s • deriv K.curve (g s)) := inc
  have first : ∀ᶠ s in 𝓝 a,
      deriv f s • V (f s)=deriv g s • V (g s)+
        (c s • (deriv g s • W (g s))+deriv c s • V (g s)) := by
    filter_upwards [af.eventually_analyticAt,ag.eventually_analyticAt,
      ac.eventually_analyticAt,incidence.eventuallyEq_nhds] with s fs gs cs equality
    have dl := (K.analytic (f s) trivial).differentiableAt.hasDerivAt.scomp s
      fs.differentiableAt.hasDerivAt
    have dr := ((K.analytic (g s) trivial).differentiableAt.hasDerivAt.scomp s
      gs.differentiableAt.hasDerivAt).add (cs.differentiableAt.hasDerivAt.smul
        ((K.analytic (g s) trivial).deriv.differentiableAt.hasDerivAt.scomp s
          gs.differentiableAt.hasDerivAt))
    exact dl.unique (dr.congr_of_eventuallyEq equality)
  have once := first.self_of_nhds
  rw [fu,gb] at once
  have onceFrame := congrArg F.frame once
  simp only [map_add,map_smul,show F.frame (V b)=_ from F.tangent,
    show F.frame (W b)=_ from F.acceleration] at onceFrame
  have secondLeft := af.deriv.differentiableAt.hasDerivAt.smul
    ((K.analytic (f a) trivial).deriv.differentiableAt.hasDerivAt.scomp a
      af.differentiableAt.hasDerivAt)
  have gV := (K.analytic (g a) trivial).deriv.differentiableAt.hasDerivAt.scomp a
    ag.differentiableAt.hasDerivAt
  have gW := (K.analytic (g a) trivial).deriv.deriv.differentiableAt.hasDerivAt.scomp a
    ag.differentiableAt.hasDerivAt
  have secondRight := (ag.deriv.differentiableAt.hasDerivAt.smul gV).add
    ((ac.differentiableAt.hasDerivAt.smul
      (ag.deriv.differentiableAt.hasDerivAt.smul gW)).add
      (ac.deriv.differentiableAt.hasDerivAt.smul gV))
  have twice := secondLeft.unique (secondRight.congr_of_eventuallyEq first)
  simp only [Function.comp_def] at twice
  rw [fu,gb] at twice
  have twiceFrame := congrArg F.frame twice
  simp only [map_add,map_smul,F.tangent,F.acceleration,F.jerk] at twiceFrame
  refine ⟨by simpa using! congrFun onceFrame 1,
    by simpa using! congrFun onceFrame 2,?_⟩
  have normal := congrFun twiceFrame 2
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_two,
    Matrix.cons_val_one,Matrix.cons_val_zero,mul_zero,mul_one,add_zero,zero_add] at normal
  simp [gb,F.acceleration] at normal
  norm_num at normal
  nlinarith only [normal]

theorem tangent_family_lateral_jets (K : AnalyticKnot) {a b u : ℝ}
    (F : TangentJetFrame K b) {f g c : ℝ → ℝ}
    (af : AnalyticAt ℝ f a) (ag : AnalyticAt ℝ g a) (ac : AnalyticAt ℝ c a)
    (fu : f a=u) (gb : g a=b)
    (inc : ∀ᶠ s in 𝓝 a,
      K.curve (f s)=K.curve (g s)+c s • deriv K.curve (g s))
    (fs : deriv f a≠0) (gs : deriv g a≠0) (cn : c a≠0) :
    F.frame (deriv K.curve u) 1≠0 ∧
    F.frame (deriv K.curve u) 2=0 ∧
    F.frame (deriv (deriv K.curve) u) 2=
      (F.frame (deriv K.curve u) 1)^2/c a := by
  obtain ⟨lateral,normal,curvature⟩ :=
    tangent_family_transverse_jets K F af ag ac fu gb inc
  have ny : F.frame (deriv K.curve u) 1≠0 := by
    intro zero
    rw [zero,mul_zero] at lateral
    exact (mul_ne_zero cn gs) lateral.symm
  have nz : F.frame (deriv K.curve u) 2=0 :=
    (mul_eq_zero.mp normal).resolve_left fs
  refine ⟨ny,nz,?_⟩
  rw [nz,mul_zero,zero_add] at curvature
  apply (eq_div_iff cn).mpr
  apply (mul_left_cancel₀ (pow_ne_zero 2 fs))
  calc
    (deriv f a)^2*(F.frame (deriv (deriv K.curve) u) 2*c a)=
        ((deriv f a)^2*F.frame (deriv (deriv K.curve) u) 2)*c a := by ring
    _=(c a*(deriv g a)^2)*c a := by rw [curvature]
    _=(c a*deriv g a)^2 := by ring
    _=(deriv f a*F.frame (deriv K.curve u) 1)^2 := by rw [lateral]
    _=(deriv f a)^2*(F.frame (deriv K.curve u) 1)^2 := by ring

end
end Trefoil
