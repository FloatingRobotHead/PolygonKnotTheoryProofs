import Intrexagon.FixedReturn.StageComparison
import Intrexagon.FixedReturn.PreparationGeometry
import Intrexagon.FixedReturn.SupportedPruning

/-!
# Removing supported cuts before the fixed-return comparison

One radius is chosen using the full finite set of original physical sites.
It precedes the fixed terminal, the smaller cut endpoints, and the subset
of unsupported windows. Supported cuts are restored by actual ambient
motions. The remaining ordered subfamily has constructed private stage
geometry and automatic earlier-chord cone protection, so opposite initial
and final knot statuses force an original-source trefoil hexagon.
-/

namespace Trefoil.FixedReturn
open Set OneHole.Extraction
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section

/-- A sufficiently small prepared collection of actual private graph cuts
with one fixed return and opposite endpoint statuses supplies a trefoil
hexagon. Supported cuts and the private-stage geometric hypotheses are
eliminated internally. The radius is uniform in the later chosen terminal,
cut endpoints, rooms, and supported/unsupported partition. -/
theorem contact_windows_prepared_opposite
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    {a t : ℝ} (exposed : Exposed K a) (short : t<a+1)
    (C : Intrexagon.ContactWindows K a t) :
    ∃ η>0, η≤C.radius ∧ η≤C.terminalRadius ∧
      ∀ f : ℝ, |f-t|<η → ¬contact K a f →
        (Intrexagon.obstructedSecants K f).Countable →
      ∀ (n : ℕ) (W : OrderedWindows a f n) (site : Fin n → ℝ),
        (∀i,site i∈physicalSites K a t) → StrictMono site →
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) →
      ∀ (rooms : Fin n → Set Space),
        Pairwise (fun i j => Disjoint (rooms i) (rooms j)) →
      ∀ (graphs : ∀i,Intrexagon.GraphCutData K a f (site i) (rooms i) (W.left i,W.right i))
        (planes : ∀_i:Fin n,AnchoredGoodCut K a f),
        (∀i,(planes i).normal (K.curve (W.left i))=(planes i).level) →
        (∀i,¬ChordReturnCollision K a (W.left i) f (W.right i)) →
        ((IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
          (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) →
        HasTrefoilHexagon K := by
  classical
  let terminal := t-C.radius/2
  let b := (t+(a+1))/2
  have bShort : b<a+1 := by dsimp [b]; linarith
  have terminalB : terminal≤b := by
    dsimp [terminal,b]
    linarith [C.positiveRadius]
  have sitesBefore : ∀s∈physicalSites K a t, a<s ∧ s<terminal := by
    intro s hs
    have bounds := C.bounds s hs
    dsimp [terminal]
    constructor <;> linarith [bounds.1,bounds.2,C.positiveRadius]
  obtain ⟨geometryRadius,geometryPositive,makeGeometry⟩ :=
    private_stage_geometries_near_finite_sites K bShort terminalB
      (physicalSites K a t) (finite_physicalSites K a t) sitesBefore
  obtain ⟨coneRadius,conePositive,coneWindow,coneTerminal,compare⟩ :=
    contact_windows_private_opposite K nonplanar exposed short C
  let η := min coneRadius (min geometryRadius (min (C.radius/2) ((a+1-t)/2)))
  have positive : 0<η := lt_min conePositive
    (lt_min geometryPositive (lt_min (half_pos C.positiveRadius)
      (half_pos (sub_pos.mpr short))))
  have smallCone : η≤coneRadius := min_le_left _ _
  have smallGeometry : η≤geometryRadius :=
    (min_le_right _ _).trans (min_le_left _ _)
  have smallLower : η≤C.radius/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallUpper : η≤(a+1-t)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have smallWindow : η≤C.radius := smallCone.trans coneWindow
  have smallTerminal : η≤C.terminalRadius := smallCone.trans coneTerminal
  refine ⟨η,positive,smallWindow,smallTerminal,?_⟩
  intro f near regular countable n W site physical ordered close rooms apart graphs planes hits finished opposite
  have terminalF : terminal≤f := by
    dsimp [terminal]
    linarith [(abs_lt.mp near).1]
  have fB : f≤b := by
    dsimp [b]
    linarith [(abs_lt.mp near).2]
  have fShort : f<a+1 := (C.nearReturn f (near.trans_le smallTerminal)).1.2
  have inside : ∀i,W.left i∈Ioo (site i-C.radius) (site i+C.radius) ∧
      W.right i∈Ioo (site i-C.radius) (site i+C.radius) := by
    intro i
    have left := abs_lt.mp ((close i).1.trans_le smallWindow)
    have right := abs_lt.mp ((close i).2.trans_le smallWindow)
    constructor <;> constructor <;> linarith
  let keep : Finset (Fin n) := Finset.univ.filter
    (fun i => ¬SupportedWindow K a f (site i-C.radius) (site i+C.radius))
  have supported : ∀i,i∉keep → SupportedWindow K a f (site i-C.radius) (site i+C.radius) := by
    intro i omitted
    by_contra unsupported
    apply omitted
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,unsupported⟩
  have restoration := W.restore_supported_cuts fShort regular site rooms apart graphs planes hits
    (fun i => site i-C.radius) (fun i => site i+C.radius) inside keep supported
  let selected : Fin keep.card ↪o Fin n := keep.orderEmbOfFin rfl
  let V := W.subfamily keep
  let chosenSite : Fin keep.card → ℝ := fun j => site (selected j)
  have chosenPhysical : ∀j,chosenSite j∈physicalSites K a t := fun j => physical (selected j)
  have chosenOrder : StrictMono chosenSite := ordered.comp selected.strictMono
  have chosenClose : ∀j,|V.left j-chosenSite j|<η ∧ |V.right j-chosenSite j|<η :=
    fun j => close (selected j)
  have unsupported : ∀j,¬SupportedWindow K a f
      (chosenSite j-C.radius) (chosenSite j+C.radius) := by
    intro j
    exact (Finset.mem_filter.mp (keep.orderEmbOfFin_mem rfl j)).2
  obtain ⟨geometry⟩ := makeGeometry f terminalF fB keep.card V chosenSite
    chosenPhysical chosenOrder.injective
    (fun j => ⟨(chosenClose j).1.trans_le smallGeometry,(chosenClose j).2.trans_le smallGeometry⟩)
  have startTrace : V.prefixTrace K.curve 0 = W.prefixTrace K.curve 0 :=
    W.subfamily_prefix_zero K.curve keep
  have endTrace : V.prefixTrace K.curve keep.card = W.mixedTrace K.curve keep :=
    W.subfamily_prefix_all K.curve keep
  have finalMotion : AmbientIsotopic (W.prefixTrace K.curve n) (V.prefixTrace K.curve keep.card) := by
    rw [endTrace]
    exact restoration
  have startStatus : IsUnknot (V.prefixTrace K.curve 0) ↔ IsUnknot (W.prefixTrace K.curve 0) := by
    rw [startTrace]
  have chosenOpposite :
      (IsUnknot (V.prefixTrace K.curve 0) ∧ ¬IsUnknot (V.prefixTrace K.curve keep.card)) ∨
      (¬IsUnknot (V.prefixTrace K.curve 0) ∧ IsUnknot (V.prefixTrace K.curve keep.card)) := by
    rcases opposite with ⟨initial,final⟩ | ⟨initial,final⟩
    · exact Or.inl ⟨startStatus.mpr initial,fun status => final (finalMotion.trans status)⟩
    · exact Or.inr ⟨fun status => initial (startStatus.mp status),finalMotion.symm.trans final⟩
  exact compare f (near.trans_le smallCone) regular countable keep.card V chosenSite
    chosenPhysical chosenOrder
    (fun j => ⟨(chosenClose j).1.trans_le smallCone,(chosenClose j).2.trans_le smallCone⟩)
    unsupported geometry (fun j => planes (selected j)) (fun j => hits (selected j))
    (fun j => finished (selected j)) chosenOpposite

end
end Trefoil.FixedReturn
