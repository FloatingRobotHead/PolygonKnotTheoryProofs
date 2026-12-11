import TrexagonCompat
import CompletedPlaneSelection
import EmbeddedHexagonMotion

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

noncomputable def resolvedVertices (K : AnalyticKnot) (t : Fin 6 → ℝ) (h : ℝ) :=
  K.curve ∘ Function.update t 5 (t 5+h)

noncomputable def resolvedTrace (K : AnalyticKnot) (t : Fin 6 → ℝ) (h : ℝ) :=
  range (polygonMap (resolvedVertices K t h))

noncomputable def SourceAt (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r h : ℝ) : Prop :=
  let u := Function.update t 5 (t 5+h)
  StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
    ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
      edge (K.curve (t 0)) (K.curve (t 5+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve (t 5)

private theorem same_on_interval (K : AnalyticKnot) (t : Fin 6 → ℝ) {a b : ℝ}
    (emb : ∀ h∈Ioo a b, Function.Injective (polygonMap (resolvedVertices K t h))) :
    ∀ u∈Ioo a b, ∀ v∈Ioo a b, AmbientIsotopic (resolvedTrace K t u) (resolvedTrace K t v) := by
  let I := Ioo a b
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let P (h : I) := resolvedTrace K t h
  have eq (h j : I) :
      Function.update (resolvedVertices K t h) 5 (K.curve (t 5+j)) = resolvedVertices K t j := by
    funext i
    by_cases e : i=5
    · subst i; simp [resolvedVertices]
    · simp [resolvedVertices,Function.update_of_ne e,e]
  have continuousVertex : Continuous (fun j : I => K.curve (t 5+j)) :=
    (continuous_iff_continuousAt.mpr (fun x => (K.analytic x trivial).continuousAt)).comp
      (continuous_const.add continuous_subtype_val)
  have localType (h : I) : ∀ᶠ j in 𝓝 h, AmbientIsotopic (P h) (P j) := by
    have near := move_sixth_vertex (resolvedVertices K t h) (emb _ h.property)
    have value : resolvedVertices K t h 5=K.curve (t 5+h) := by simp [resolvedVertices]
    rw [value] at near
    filter_upwards [continuousVertex.continuousAt.eventually near] with j move
    rw [eq h j] at move; exact move
  intro u hu v hv
  let S := {s : I | AmbientIsotopic (resolvedTrace K t u) (P s)}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact (localType w).mono (fun _ h => AmbientIsotopic.trans hw h)
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact (localType w).mono (fun _ h yes => hw (AmbientIsotopic.trans yes h.symm))
  have all := (show IsClopen S from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ
    (show S.Nonempty from ⟨⟨u,hu⟩,AmbientIsotopic.refl _⟩)
  exact (show (⟨v,hv⟩ : I)∈S by rw [all]; trivial)

structure StablePair (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r δ : ℝ) : Prop where
  positive : 0<δ
  source : ∀ h, 0 < |h| → |h| < δ → SourceAt K t l r h
  positiveType : ∀ h∈Ioo 0 δ, AmbientIsotopic (resolvedTrace K t h) (resolvedTrace K t (δ/2))
  negativeType : ∀ h∈Ioo (-δ) 0, AmbientIsotopic (resolvedTrace K t h) (resolvedTrace K t (-(δ/2)))

theorem stable_resolution_pair {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r : ℝ}
    (family : SourceResolutions K t l r) : ∃ δ, StablePair K t l r δ := by
  change ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → SourceAt K t l r h at family
  obtain ⟨δ,hδ,all⟩ := Metric.eventually_nhds_iff.mp family
  have source (h : ℝ) (nz : 0 < |h|) (small : |h| < δ) := all (y:=h) (by simpa [Real.dist_eq] using! small) (abs_pos.mp nz)
  have pos (h : ℝ) (hh : h∈Ioo 0 δ) := source h (abs_pos.mpr hh.1.ne') (by rw [abs_of_pos hh.1]; exact hh.2)
  have neg (h : ℝ) (hh : h∈Ioo (-δ) 0) := source h (abs_pos.mpr hh.2.ne) (by rw [abs_of_neg hh.2]; linarith [hh.1])
  refine ⟨δ,hδ,source,?_,?_⟩
  · exact fun h hh => same_on_interval K t (fun x hx => (pos x hx).2.2.1) h hh _ ⟨by linarith,by linarith⟩
  · exact fun h hh => same_on_interval K t (fun x hx => (neg x hx).2.2.1) h hh _ ⟨by linarith,by linarith⟩

theorem pair_classification_propagates {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r δ : ℝ}
    (pair : StablePair K t l r δ) {m : Bool}
    (one : AmbientIsotopic (resolvedTrace K t (δ/2)) (torusTrefoil m) ∨
      AmbientIsotopic (resolvedTrace K t (-(δ/2))) (torusTrefoil m)) :
    ∃ᶠ h in 𝓝 (0:ℝ), h≠0 ∧ AmbientIsotopic (resolvedTrace K t h) (torusTrefoil m) := by
  rw [Filter.Frequently,Metric.eventually_nhds_iff]
  rintro ⟨ε,ep,never⟩
  let a := min δ ε/2
  have ap : 0<a := half_pos (lt_min pair.positive ep)
  have ad : a<δ := (half_lt_self (lt_min pair.positive ep)).trans_le (min_le_left _ _)
  have ae : a<ε := (half_lt_self (lt_min pair.positive ep)).trans_le (min_le_right _ _)
  rcases one with plus|minus
  · exact never (y:=a) (by simpa [Real.dist_eq,abs_of_pos ap] using! ae) ⟨ap.ne',(pair.positiveType a ⟨ap,ad⟩).trans plus⟩
  · exact never (y:=-a) (by simpa [Real.dist_eq,abs_of_pos ap] using! ae) ⟨(neg_lt_zero.mpr ap).ne,
      (pair.negativeType (-a) ⟨neg_lt_neg ad,neg_lt_zero.mpr ap⟩).trans minus⟩

noncomputable def SinglePairClassification : Prop :=
  ∀ (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) (P : Space) (G : GoodCut K),
    NonsplitQuad K (t 0) l r (t 5) →
    G.normal (K.curve (t 0))=G.level → G.normal (K.curve r)=G.level → G.normal (K.curve (t 5))=G.level →
    (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve (t 0)) (K.curve (t 5)) w) →
    SmoothedCase K t l r P → ∀ δ, StablePair K t l r δ →
    ∃ m, AmbientIsotopic (resolvedTrace K t (δ/2)) (torusTrefoil m) ∨
      AmbientIsotopic (resolvedTrace K t (-(δ/2))) (torusTrefoil m)

theorem smoothed_classification_of_single_pair (identify : SinglePairClassification) :
    SmoothedResolutionClassification := by
  intro K t l r P G quad a b c hit smooth family
  obtain ⟨δ,pair⟩ := stable_resolution_pair family
  obtain ⟨m,knot⟩ := identify K t l r P G quad a b c hit smooth δ pair
  exact (pair_classification_propagates pair knot).mono (fun _ h => ⟨h.1,m,h.2⟩)

theorem single_pair_iff_smoothed : SinglePairClassification ↔ SmoothedResolutionClassification := by
  refine ⟨smoothed_classification_of_single_pair,?_⟩
  intro classify K t l r P G quad a b c hit smooth δ pair
  have near : ∀ᶠ h in 𝓝 (0:ℝ), |h| < δ := by
    exact Metric.eventually_nhds_iff.mpr ⟨δ,pair.positive,fun y hy => by simpa [Real.dist_eq] using! hy⟩
  have family : SourceResolutions K t l r :=
    near.mono (fun h small nz => pair.source h (abs_pos.mpr nz) small)
  obtain ⟨h,⟨nz,m,knot⟩,small⟩ := ((classify K t l r P G quad a b c hit smooth family).and_eventually near).exists
  refine ⟨m,?_⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    rw [abs_of_neg neg] at small
    exact (pair.negativeType h ⟨by linarith,neg⟩).symm.trans knot
  · left
    rw [abs_of_pos pos] at small
    exact (pair.positiveType h ⟨pos,small⟩).symm.trans knot

theorem main_from_transfer_and_single_pair (transfer : SmoothingTransfer)
    (identify : SinglePairClassification) : MainClaim :=
  main_from_transfer_and_smoothed_classification transfer (smoothed_classification_of_single_pair identify)

end
end Trefoil.OneHole.Extraction
