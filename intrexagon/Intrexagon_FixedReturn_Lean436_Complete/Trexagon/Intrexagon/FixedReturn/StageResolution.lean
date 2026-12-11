import Intrexagon.FixedReturn.OriginalResolution

/-!
# Local resolutions of the actual ordered stage

The private height coordinate is constructed from the original source
window.  Its remote obstacle is the complement of the private ball, whose
clearance follows from the actual advancing image.  All fixed-stage points
are then covered by the retained safety inequalities.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

namespace PrivateStageGeometry

def coordinates {K : AnalyticKnot} {a f : ℝ} {n : ℕ}
    {W : OrderedWindows a f n} {i : Fin n} (G : PrivateStageGeometry K W i) :
    HeightCoordinates K G.height G.sourceLeft G.sourceRight :=
  heightCoordinates K G.height G.source_order G.height_increasing

def resolutionTrace {K : AnalyticKnot} {a f : ℝ} {n : ℕ}
    {W : OrderedWindows a f n} {i : Fin n} (G : PrivateStageGeometry K W i)
    (d₀ amplitude : ℝ) (χ : ℝ → ℝ) (N : Space) : Set Space :=
  W.fixedTrace K.curve i ∪ G.coordinates.bumpedSourceTrace
    (W.left i) d₀ (W.right i) amplitude χ N

/-- Actual nearby stages are ambiently isotopic, relative to every fixed
stage point, to transverse resolutions supported in the chosen crossing
ball.  The analytic signed amplitude has a proved simple zero. -/
theorem actual_stage_crossing_ball_resolutions
    {K : AnalyticKnot} {a f d₀ δ : ℝ} {n : ℕ}
    {W : OrderedWindows a f n} {i : Fin n} (G : PrivateStageGeometry K W i)
    {plane : AnchoredGoodCut K a f}
    (cut : OriginalArcCut K a (W.left i) d₀ f plane)
    (inside : d₀∈Ioo (W.left i) (W.right i)) (radius : 0<δ) :
    ∃ (N : Space) (lam mu z χ : ℝ → ℝ),
      plane.normal N=1 ∧ G.height N=0 ∧
      lam d₀∈Ioo (0:ℝ) 1 ∧ mu d₀∈Ioo (0:ℝ) 1 ∧
      edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)=
        edge (K.curve a) (K.curve f) (mu d₀) ∧
      AnalyticAt ℝ z d₀ ∧ z d₀=0 ∧
      HasDerivAt z (lam d₀*plane.normal (deriv K.curve d₀)) d₀ ∧
      lam d₀*plane.normal (deriv K.curve d₀)≠0 ∧
      Continuous χ ∧ (∀x,χ x∈Icc (0:ℝ) 1) ∧
      Function.support χ ⊆ Ioo (G.height (K.curve (W.left i))) (G.height (K.curve d₀)) ∧
      χ (G.height (K.curve (W.left i))+
        lam d₀*(G.height (K.curve d₀)-G.height (K.curve (W.left i))))=1 ∧
      χ (G.height (K.curve (W.left i)))=0 ∧ χ (G.height (K.curve (W.right i)))=0 ∧
      (∀amp:ℝ, edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)+amp • N∈
        G.resolutionTrace d₀ amp χ N) ∧
      ∀ᶠ dstar in 𝓝 d₀, dstar≠d₀ → z dstar≠0 ∧
        AmbientIsotopicFixing (W.fixedTrace K.curve i)
          (W.stageTrace K.curve i dstar) (G.resolutionTrace d₀ (z dstar) χ N) ∧
        G.resolutionTrace d₀ (z dstar) χ N \
            ball (edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)) δ =
          W.stageTrace K.curve i d₀ \
            ball (edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)) δ := by
  let H := G.coordinates
  let remote : Set Space := (ball G.center G.radius)ᶜ
  have cmem := Ioo_subset_Icc_self G.cut_interior
  have central_clear : Disjoint
      (chordTrace K.curve (W.left i) d₀ ∪ K.curve '' Icc d₀ (W.right i)) remote := by
    apply Set.disjoint_left.mpr
    intro Y hY outside
    have active : Y∈H.advance (W.left i) d₀ '' Icc (W.left i) (W.right i) := by
      rw [H.advance_image cmem G.window_end (Ioo_subset_Icc_self inside)]
      exact hY
    obtain ⟨t,ht,rfl⟩ := active
    exact outside (H.advance_mem_ball cmem G.window_end (Ioo_subset_Icc_self inside)
      ht G.center G.original_inside)
  have fixed : W.fixedTrace K.curve i ⊆
      (remote ∪ chordTrace K.curve a f) ∪
        {Y:Space | G.height Y≤G.height (K.curve (W.left i)) ∨
          G.height (K.curve (W.right i))≤G.height Y} := by
    intro Y hY
    rcases G.retained_safe Y hY with onReturn | far | low | high
    · exact Or.inl (Or.inr onReturn)
    · exact Or.inl (Or.inl (not_lt_of_ge far))
    · exact Or.inr (Or.inl low)
    · exact Or.inr (Or.inr high)
  obtain ⟨N,lam,mu,z,χ,normalN,horizontal,hlam,hmu,crossing,analytic,central,
    derivative,continuous,bounds,prefixSupport,plateau,leftZero,rightZero,atBump,near⟩ :=
      H.actual_crossing_ball_resolutions cut G.cut_interior G.window_end inside (W.order i).2.2
        G.derivative_nonzero radius remote isOpen_ball.isClosed_compl central_clear
        (W.fixedTrace K.curve i) fixed
  have derivative_nonzero : lam d₀*plane.normal (deriv K.curve d₀)≠0 :=
    mul_ne_zero hlam.1.ne' (plane.transverse d₀ cut.hits.2)
  have fixed_return : W.fixedTrace K.curve i ∪ chordTrace K.curve a f = W.fixedTrace K.curve i :=
    union_eq_self_of_subset_right (fun _ h => Or.inr h)
  refine ⟨N,lam,mu,z,χ,normalN,horizontal,hlam,hmu,crossing,analytic,central,derivative,
    derivative_nonzero,continuous,bounds,prefixSupport,plateau,leftZero,rightZero,
    fun amp => Or.inr (atBump amp),?_⟩
  filter_upwards [near,isOpen_Ioo.mem_nhds inside] with dstar result hdstar
  intro different
  obtain ⟨nonzero,motion,outside⟩ := result different
  rw [fixed_return,←W.stageTrace_decomposition K.curve i (Ioo_subset_Icc_self hdstar)] at motion
  rw [←W.stageTrace_decomposition K.curve i (Ioo_subset_Icc_self inside)] at outside
  exact ⟨nonzero,motion,outside⟩

/-- The actual private stage has a fixed transverse direction and analytic
signed amplitude before any choice of crossing-ball radius, support window,
or amplitude bound.  Every later localization uses that same frame. -/
theorem actual_stage_uniform_resolutions
    {K : AnalyticKnot} {a f d₀ : ℝ} {n : ℕ}
    {W : OrderedWindows a f n} {i : Fin n} (G : PrivateStageGeometry K W i)
    {plane : AnchoredGoodCut K a f}
    (cut : OriginalArcCut K a (W.left i) d₀ f plane)
    (inside : d₀∈Ioo (W.left i) (W.right i)) :
    ∃ (N : Space) (lam mu z : ℝ → ℝ),
      plane.normal N=1 ∧ G.height N=0 ∧
      lam d₀∈Ioo (0:ℝ) 1 ∧ mu d₀∈Ioo (0:ℝ) 1 ∧
      edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)=
        edge (K.curve a) (K.curve f) (mu d₀) ∧
      AnalyticAt ℝ z d₀ ∧ z d₀=0 ∧
      HasDerivAt z (lam d₀*plane.normal (deriv K.curve d₀)) d₀ ∧
      lam d₀*plane.normal (deriv K.curve d₀)≠0 ∧
      ∀ δ supportL supportU amplitudeBound : ℝ, 0<δ →
        G.height (K.curve (W.left i))+
          lam d₀*(G.height (K.curve d₀)-G.height (K.curve (W.left i)))∈
            Ioo supportL supportU → 0<amplitudeBound →
        ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀x,χ x∈Icc (0:ℝ) 1) ∧
          Function.support χ ⊆ Ioo (G.height (K.curve (W.left i))) (G.height (K.curve d₀)) ∧
          Function.support χ ⊆ Ioo supportL supportU ∧
          χ (G.height (K.curve (W.left i))+
            lam d₀*(G.height (K.curve d₀)-G.height (K.curve (W.left i))))=1 ∧
          χ (G.height (K.curve (W.left i)))=0 ∧ χ (G.height (K.curve (W.right i)))=0 ∧
          (∀amp:ℝ, edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)+amp • N∈
            G.resolutionTrace d₀ amp χ N) ∧
          ∀ᶠ dstar in 𝓝 d₀, dstar≠d₀ → z dstar≠0 ∧ |z dstar|<amplitudeBound ∧
            AmbientIsotopicFixing (W.fixedTrace K.curve i)
              (W.stageTrace K.curve i dstar) (G.resolutionTrace d₀ (z dstar) χ N) ∧
            G.resolutionTrace d₀ (z dstar) χ N \
                ball (edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)) δ =
              W.stageTrace K.curve i d₀ \
                ball (edge (K.curve (W.left i)) (K.curve d₀) (lam d₀)) δ := by
  let H := G.coordinates
  let remote : Set Space := (ball G.center G.radius)ᶜ
  have cmem := Ioo_subset_Icc_self G.cut_interior
  have central_clear : Disjoint
      (chordTrace K.curve (W.left i) d₀ ∪ K.curve '' Icc d₀ (W.right i)) remote := by
    apply Set.disjoint_left.mpr
    intro Y hY outside
    have active : Y∈H.advance (W.left i) d₀ '' Icc (W.left i) (W.right i) := by
      rw [H.advance_image cmem G.window_end (Ioo_subset_Icc_self inside)]
      exact hY
    obtain ⟨t,ht,rfl⟩ := active
    exact outside (H.advance_mem_ball cmem G.window_end (Ioo_subset_Icc_self inside)
      ht G.center G.original_inside)
  have fixed : W.fixedTrace K.curve i ⊆
      (remote ∪ chordTrace K.curve a f) ∪
        {Y:Space | G.height Y≤G.height (K.curve (W.left i)) ∨
          G.height (K.curve (W.right i))≤G.height Y} := by
    intro Y hY
    rcases G.retained_safe Y hY with onReturn | far | low | high
    · exact Or.inl (Or.inr onReturn)
    · exact Or.inl (Or.inl (not_lt_of_ge far))
    · exact Or.inr (Or.inl low)
    · exact Or.inr (Or.inr high)
  obtain ⟨N,lam,mu,z,normalN,horizontal,hlam,hmu,crossing,analytic,central,
    derivative,derivative_nonzero,uniform⟩ :=
      H.actual_crossing_uniform_resolutions cut G.cut_interior G.window_end inside (W.order i).2.2
        G.derivative_nonzero remote isOpen_ball.isClosed_compl central_clear
        (W.fixedTrace K.curve i) fixed
  have fixed_return : W.fixedTrace K.curve i ∪ chordTrace K.curve a f = W.fixedTrace K.curve i :=
    union_eq_self_of_subset_right (fun _ h => Or.inr h)
  refine ⟨N,lam,mu,z,normalN,horizontal,hlam,hmu,crossing,analytic,central,
    derivative,derivative_nonzero,?_⟩
  intro δ supportL supportU amplitudeBound radius supportWindow amplitudePositive
  obtain ⟨χ,continuous,bounds,prefixSupport,requestedSupport,plateau,leftZero,rightZero,atBump,near⟩ :=
    uniform δ supportL supportU amplitudeBound radius supportWindow amplitudePositive
  refine ⟨χ,continuous,bounds,prefixSupport,requestedSupport,plateau,leftZero,rightZero,
    fun amp => Or.inr (atBump amp),?_⟩
  filter_upwards [near,isOpen_Ioo.mem_nhds inside] with dstar result hdstar
  intro different
  obtain ⟨nonzero,small,motion,outside⟩ := result different
  rw [fixed_return,←W.stageTrace_decomposition K.curve i (Ioo_subset_Icc_self hdstar)] at motion
  rw [←W.stageTrace_decomposition K.curve i (Ioo_subset_Icc_self inside)] at outside
  exact ⟨nonzero,small,motion,outside⟩

end PrivateStageGeometry
end
end Trefoil.FixedReturn
