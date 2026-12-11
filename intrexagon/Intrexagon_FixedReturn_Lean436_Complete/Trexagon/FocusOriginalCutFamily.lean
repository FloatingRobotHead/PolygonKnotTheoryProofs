import TrexagonCompat
import FocusEndpointPencil

noncomputable section
namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

def originalScreen (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : CutPoint := F (K.curve (base+s)-K.curve anchor)

def originalScreenX (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : ℝ := (originalScreen K F anchor base s).1

def originalScreenY (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : ℝ := (originalScreen K F anchor base s).2.1

def originalScreenZ (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : ℝ := (originalScreen K F anchor base s).2.2

theorem originalScreen_analytic (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : AnalyticAt ℝ (originalScreen K F anchor base) s :=
  (F.analyticAt _).comp (((K.analytic (base+s) trivial).comp
    (analyticAt_const.add analyticAt_id)).sub analyticAt_const)

theorem originalScreenX_analytic (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : AnalyticAt ℝ (originalScreenX K F anchor base) s :=
  analyticAt_fst.comp (originalScreen_analytic K F anchor base s)

theorem originalScreenY_analytic (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : AnalyticAt ℝ (originalScreenY K F anchor base) s :=
  analyticAt_fst.comp (analyticAt_snd.comp (originalScreen_analytic K F anchor base s))

theorem originalScreenZ_analytic (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor base s : ℝ) : AnalyticAt ℝ (originalScreenZ K F anchor base) s :=
  analyticAt_snd.comp (analyticAt_snd.comp (originalScreen_analytic K F anchor base s))

def regularizedOriginalPoint (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (focus s δ : ℝ) : Space := K.curve (focus+s)+F.symm (0,0,δ*s)

@[simp] theorem regularizedOriginalPoint_zero (K : AnalyticKnot)
    (F : Space ≃L[ℝ] CutPoint) (focus s : ℝ) :
    regularizedOriginalPoint K F focus s 0=K.curve (focus+s) := by
  simp [regularizedOriginalPoint]

theorem regularizedOriginalPoint_screen (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor focus s δ : ℝ) :
    F (regularizedOriginalPoint K F focus s δ-K.curve anchor)=
      sourceCut (originalScreenX K F anchor focus) (originalScreenY K F anchor focus)
        (originalScreenZ K F anchor focus) s δ := by
  rw [regularizedOriginalPoint,add_sub_right_comm,map_add,F.apply_symm_apply]
  simp [sourceCut,originalScreenX,originalScreenY,originalScreenZ,originalScreen,Prod.add_def]

private theorem original_edge_screen (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor : ℝ) (A B : Space) (k : ℝ) :
    F (edge A B k-K.curve anchor)=cutMix (F (A-K.curve anchor)) (F (B-K.curve anchor)) k := by
  rw [cutMix,←map_smul,←map_smul,←map_add]
  congr 1
  dsimp [edge]
  module

theorem original_symmetric_cut_family (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor focus outer : ℝ) {b ε : ℝ}
    (hp : 0 < originalScreenX K F anchor focus 0)
    (ahead : originalScreenX K F anchor focus 0 < originalScreenX K F anchor outer 0)
    (focalY : (originalScreenY_analytic K F anchor focus 0).order=2)
    (hb : 0 < b)
    (focalZ : Tendsto (fun s => originalScreenZ K F anchor focus s/s^3)
      (𝓝[≠] 0) (𝓝 b))
    (outerY : originalScreenY K F anchor outer 0=0)
    (transverse : deriv (originalScreenY K F anchor outer) 0≠0)
    (outerZ : (originalScreenZ_analytic K F anchor outer 0).order=2)
    (ep : 0 < ε) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ τ w : C(RegularizationStrength,ℝ),
      Continuous (fun δ => K.curve (outer+τ δ)) ∧
      ∀ δ : RegularizationStrength,
        |τ δ| < ε ∧ (k δ : ℝ) ∈ Ioo (0:ℝ) 1 ∧ w δ ∈ Ioo (0:ℝ) 1 ∧
        edge (regularizedOriginalPoint K F focus (-h) δ)
          (regularizedOriginalPoint K F focus h δ) (k δ)=
          edge (K.curve anchor) (K.curve (outer+τ δ)) (w δ) ∧
        |originalScreenZ K F anchor outer (τ δ)| ≤ B*h^4 := by
  let x := originalScreenX K F anchor focus
  let y := originalScreenY K F anchor focus
  let z := originalScreenZ K F anchor focus
  let X := originalScreenX K F anchor outer
  let Y := originalScreenY K F anchor outer
  let Z := originalScreenZ K F anchor outer
  let m := x 0/2
  let M := (x 0+X 0)/2
  have mp : 0 < m := half_pos hp
  have Mp : 0 < M := by dsimp [M]; linarith
  have xlow : m < x 0 := half_lt_self hp
  have xhigh : x 0 < M := by dsimp [M]; linarith
  have far : M < X 0 := by dsimp [M]; linarith
  have xlim := (originalScreenX_analytic K F anchor focus 0).continuousAt.tendsto
  have lower : ∀ᶠ s in 𝓝 (0:ℝ), m < x s := (tendsto_order.mp xlim).1 m xlow
  have upper : ∀ᶠ s in 𝓝 (0:ℝ), x s < M := (tendsto_order.mp xlim).2 M xhigh
  obtain ⟨C,Cp,ybound⟩ := quadratic_outer_height_bound
    (originalScreenY_analytic K F anchor focus 0) focalY
  have source : ∀ᶠ s in 𝓝 (0:ℝ), x s ∈ Icc m M ∧ |y s| ≤ C*s^2 := by
    filter_upwards [lower,upper,ybound] with s lo hi yy
    exact ⟨⟨lo.le,hi.le⟩,yy⟩
  obtain ⟨B,Bp,r,rp,family⟩ := symmetric_cut_on_source_branch x y z X Y Z
    mp Mp Cp.le hb ep source focalZ (originalScreenX_analytic K F anchor outer 0)
    (originalScreenY_analytic K F anchor outer 0) (originalScreenZ_analytic K F anchor outer 0)
    far outerY transverse outerZ
  refine ⟨B,Bp,r,rp,?_⟩
  intro h hh
  obtain ⟨k,τ,w,_,all⟩ := family h hh
  refine ⟨k,τ,w,(K.analytic.contDiff (n := 1)).continuous.comp
    (continuous_const.add τ.continuous),?_⟩
  intro δ
  obtain ⟨small,ki,wi,ct,bound⟩ := all δ
  refine ⟨small,ki,wi,?_,bound⟩
  have eq : F (edge (regularizedOriginalPoint K F focus (-h) δ)
      (regularizedOriginalPoint K F focus h δ) (k δ)-K.curve anchor)=
      F (edge (K.curve anchor) (K.curve (outer+τ δ)) (w δ)-K.curve anchor) := by
    rw [original_edge_screen,regularizedOriginalPoint_screen,regularizedOriginalPoint_screen,
      original_edge_screen]
    simpa only [cutMix,sub_self,map_zero,smul_zero,zero_add] using! ct
  exact sub_left_inj.mp (F.injective eq)

end Trefoil.MovingFocus
