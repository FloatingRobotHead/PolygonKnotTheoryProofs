import TrexagonCompat
import Trefoil.FullLineBranches
import RestoreTransverseSite

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section
open private coordinate_pair from RestoreTransverseSite
open private triple_independent from Trefoil.TangentRulingJets

noncomputable def lineVelocity (K : AnalyticKnot) (e : ℝ → ℝ) (a x : ℝ) :=
  (1-x) • deriv K.curve a + x • (deriv e a • deriv K.curve (e a))

noncomputable def FocalCoordinate (K : AnalyticKnot) (e : ℝ → ℝ) (a x : ℝ) :=
  ∃ c : ℝ, lineVelocity K e a x = c • (K.curve (e a)-K.curve a)

structure TrackedHit {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t) (u z : ℝ) where
  g : ℝ → ℝ
  h : ℝ → ℝ
  ag : AnalyticAt ℝ g a
  ah : AnalyticAt ℝ h a
  source : g a=u
  location : h a=z
  incidence : ∀ᶠ s in 𝓝 a, K.curve (g s)=edge (K.curve s) (K.curve (R.endpoint s)) (h s)
  speed : deriv g a≠0 ∨ ∀ᶠ s in 𝓝 a, g s=u
  vertex : vertexDet K (a,u)=0 → ∀ᶠ s in 𝓝 a, vertexDet K (s,g s)=0
  tangent : (∃ c : ℝ, deriv K.curve u=c • (K.curve t-K.curve a)) →
    ∀ᶠ s in 𝓝 a, ∃ c : ℝ, deriv K.curve (g s)=c • (K.curve (R.endpoint s)-K.curve s)

theorem FullLineTracking.hit {K : AnalyticKnot} {a t u z : ℝ} (R : FullLineTracking K a t)
    (eq : K.curve u=edge (K.curve a) (K.curve t) z) : Nonempty (TrackedHit R u z) := by
  obtain ⟨g,h,ag,ah,gu,hz,sp,inc,_,tan,vertex⟩ := R.branches u z eq
  exact ⟨⟨g,h,ag,ah,gu,hz,inc,sp,vertex,tan⟩⟩

theorem TrackedHit.velocity {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t} (P : TrackedHit R u z) :
    deriv P.g a • deriv K.curve u = lineVelocity K R.endpoint a z +
      deriv P.h a • (K.curve t-K.curve a) := by
  simpa only [lineVelocity,P.source,P.location,R.atAnchor] using!
    moving_line_tangent_equation K R.analytic.differentiableAt P.ag.differentiableAt P.ah.differentiableAt P.incidence

theorem TrackedHit.lateral {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t} (P : TrackedHit R u z)
    (lateral : ¬FocalCoordinate K R.endpoint a z) :
    deriv P.g a≠0 ∧ ¬∃ k : ℝ, deriv K.curve u=k • (K.curve t-K.curve a) := by
  have eq := P.velocity
  constructor
  · intro van
    apply lateral
    refine ⟨-deriv P.h a,?_⟩
    rw [van,zero_smul] at eq
    rw [R.atAnchor,neg_smul]
    exact eq_neg_of_add_eq_zero_left eq.symm
  · rintro ⟨k,par⟩
    apply lateral
    refine ⟨deriv P.g a*k-deriv P.h a,?_⟩
    rw [par,smul_smul] at eq
    rw [R.atAnchor,sub_smul,eq]
    abel

theorem TrackedHit.stationary_at_focus {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t}
    (P : TrackedHit R u z) (focal : FocalCoordinate K R.endpoint a z)
    (transverse : ¬∃ c : ℝ, deriv K.curve u=c • (K.curve t-K.curve a)) :
    ∀ᶠ s in 𝓝 a, g P s=u := by
  rcases P.speed with nz|fixed
  · obtain ⟨m,eq⟩ := focal
    rw [R.atAnchor] at eq
    have v := P.velocity
    rw [eq,←add_smul] at v
    apply False.elim
    apply transverse
    refine ⟨(deriv P.g a)⁻¹*(m+deriv P.h a),?_⟩
    rw [mul_smul,←v,smul_smul,inv_mul_cancel₀ nz,one_smul]
  · exact fixed

theorem TrackedHit.stationary_transverse {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t}
    (P : TrackedHit R u z) (np : ¬LiesInPlane K) (fixed : ∀ᶠ s in 𝓝 a, P.g s=u) :
    vertexDet K (a,u)≠0 := by
  intro zero
  apply fixed_vertex_not_flat K np a u
  filter_upwards [P.vertex zero,fixed] with s eq stays
  simpa only [stays] using! eq

theorem FullLineTracking.unique_focus {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t)
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a]) :
    ∀ x y, FocalCoordinate K R.endpoint a x → FocalCoordinate K R.endpoint a y → x=y := by
  obtain ⟨_,N,_,_,d,v⟩ := coordinate_pair anchor
  have scalar (x) (hx : FocalCoordinate K R.endpoint a x) :
      1-x+x*N (deriv R.endpoint a • deriv K.curve t)=0 := by
    obtain ⟨c,eq⟩ := hx
    unfold lineVelocity at eq
    rw [R.atAnchor] at eq
    simpa only [map_add,map_smul,smul_eq_mul,d,v,mul_one,mul_zero] using! congrArg N eq
  intro x y hx hy
  have ex := scalar x hx
  have ey := scalar y hy
  nlinarith only [ex,ey,congrArg (x*·) ey,congrArg (y*·) ex]

theorem FullLineTracking.no_focus_of_rank_three {K : AnalyticKnot} {a t : ℝ} (R : FullLineTracking K a t)
    (nondev : rulingDet K R.endpoint a ≠ 0) (x : ℝ) : ¬FocalCoordinate K R.endpoint a x := by
  rintro ⟨k,eq⟩
  let A := deriv K.curve a
  let D := K.curve (R.endpoint a)-K.curve a
  let B := deriv R.endpoint a • deriv K.curve (R.endpoint a)
  have rank : LinearIndependent ℝ ![A,D,B] := triple_independent nondev
  have zero : (1-x) • A + (-k) • D + x • B=0 := by
    change (1-x) • A+x • B=k • D at eq
    rw [neg_smul,←eq]
    abel
  have coeff := Fintype.linearIndependent_iff.mp rank ![1-x,-k,x] (by simpa [Fin.sum_univ_three] using! zero)
  have h : 1-x=0 := coeff 0
  have v : x=0 := coeff 2
  linarith

theorem TrackedHit.regression {K : AnalyticKnot} {a t u z : ℝ} {R : FullLineTracking K a t}
    (P : TrackedHit R u z) (ex : Exposed K a) (ne : K.curve u≠K.curve a)
    (frame : TangentJetFrame K u) (parallel : ∃ d : ℝ, deriv K.curve u=d • (K.curve t-K.curve a)) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c a ∧ c a≠0 ∧
      (∀ᶠ s in 𝓝 a, K.curve s=K.curve (P.g s)+c s • deriv K.curve (P.g s)) ∧
      deriv P.g a≠0 ∧ frame.frame (deriv K.curve a) 1=c a*deriv P.g a ∧ frame.frame (deriv K.curve a) 2=0 := by
  obtain ⟨j,nz⟩ : ∃ j, deriv K.curve u j≠0 := by
    by_contra! all
    exact K.regular u (by ext j; exact all j)
  let V (s : ℝ) := deriv K.curve (P.g s)
  let X (s : ℝ) := K.curve s-K.curve (P.g s)
  let c (s : ℝ) := X s j / V s j
  have av : AnalyticAt ℝ V a := (K.analytic _ trivial).deriv.comp P.ag
  have ax : AnalyticAt ℝ X a := (K.analytic _ trivial).sub ((K.analytic _ trivial).comp P.ag)
  have vj : AnalyticAt ℝ (fun s => V s j) a := ((EuclideanSpace.proj (𝕜:=ℝ) j).analyticAt _).comp av
  have vn : V a j≠0 := by simpa [V,P.source] using! nz
  have ac : AnalyticAt ℝ c a := (((EuclideanSpace.proj (𝕜:=ℝ) j).analyticAt _).comp ax).div vj vn
  have inc : ∀ᶠ s in 𝓝 a, K.curve s=K.curve (P.g s)+c s • V s := by
    filter_upwards [P.tangent parallel,P.incidence,vj.continuousAt.eventually_ne vn] with s tan hit nonzero
    obtain ⟨d,along⟩ := tan
    have dn : d≠0 := by intro h; rw [h,zero_smul] at along; exact K.regular _ along
    have rel : X s=(-P.h s/d) • V s := by
      change K.curve s-K.curve (P.g s)=(-P.h s/d) • deriv K.curve (P.g s)
      rw [along,smul_smul,div_mul_cancel₀ _ dn,hit]
      unfold edge; module
    have corr : c s= -P.h s/d := (div_eq_iff nonzero).mpr (congrArg (fun v : Space => v j) rel)
    rw [corr,←rel]; dsimp [X]; abel
  have cn : c a≠0 := by
    intro zero
    have base := inc.self_of_nhds
    rw [zero,zero_smul,add_zero,P.source] at base
    exact ne base.symm
  exact ⟨c,ac,cn,inc,tangent_branch_speed K ex ne frame P.ag ac P.source rfl inc⟩

end
end Trefoil.OneHole.Extraction
