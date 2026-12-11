import TrexagonCompat
import Trefoil.ProtectedSwitchReduction
import Trefoil.RegularizeSpanningSphere
import Trefoil.UniformMovingPassage

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Nondevelopable Chunk9 Chunk9.Integration
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

theorem ordinary_switch_on_full_chambers (D : ContactRuling K a t) {E : CrossingWindow K}
    (anchor : E.a = a) (C : MarkedCrossingChart E) (first : Bool)
    (split : SphereSeparated (range (C.smoothingCircle E.b first)) (range (C.smoothingCircle E.b (!first))))
    (spheres : CompatibleSliceSpheres C first) :
    ∀ l ∈ Ioo E.p E.b, ∀ r ∈ Ioo E.b E.q,
      IsUnknot (E.D.family l) ↔ IsUnknot (E.D.family r) := by
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  have fan (s) (hs : s ∈ Ioo E.p E.q) : Nonempty (Slide.SourceFan K E.a s) := by
    rw [anchor]
    apply D.fans
    rw [←anchor]
    exact ⟨aL.trans (Lp.trans hs.1),hs.2.trans (qR.trans Ra)⟩
  have near (s) (hs : s ∈ Ioo E.p E.q) (sb : s ≠ E.b) :=
    E.D.regular_motion E.anchor Ra ⟨(Lp.trans hs.1).le,(hs.2.trans qR).le⟩ (fan s hs).some
      (mt (E.isolated s hs).mp sb)
  obtain ⟨h,hp,compare⟩ := ordinary_comparison_from_physical_spheres C (fan E.b ⟨pb,bq⟩).some first split spheres
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr (show E.b-h < E.b by linarith)
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr (show E.b < E.b+h by linarith)
  obtain ⟨left,right,status⟩ := compare s hs v hv
  intro l hl r hr
  have L := family_motion_on_connected E.D.family isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo E.p E.b) => near x ⟨hx.1,hx.2.trans bq⟩ hx.2.ne) hl left
  have R := family_motion_on_connected E.D.family isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo E.b E.q) => near x ⟨pb.trans hx.1,hx.2⟩ hx.1.ne') hr right
  exact ⟨fun u => R.trans (status.mp (L.symm.trans u)),fun u => L.trans (status.mpr (R.symm.trans u))⟩

structure OrdinarySwitchRealization (K : AnalyticKnot) (a : ℝ) (S T : Set Space) where
  window : CrossingWindow K
  sameAnchor : window.a = a
  chart : MarkedCrossingChart window
  first : Bool
  split : SphereSeparated (range (chart.smoothingCircle window.b first))
    (range (chart.smoothingCircle window.b (!first)))
  spheres : CompatibleSliceSpheres chart first
  leftTime : ℝ
  rightTime : ℝ
  left_regular : leftTime ∈ Ioo window.p window.b
  right_regular : rightTime ∈ Ioo window.b window.q
  identifies :
    (AmbientIsotopic S (window.D.family leftTime) ∧ AmbientIsotopic T (window.D.family rightTime)) ∨
    (AmbientIsotopic T (window.D.family leftTime) ∧ AmbientIsotopic S (window.D.family rightTime))

theorem OrdinarySwitchRealization.same_status {S T : Set Space}
    (P : OrdinarySwitchRealization K a S T) (D : ContactRuling K a t) :
    IsUnknot S ↔ IsUnknot T := by
  have cmp := ordinary_switch_on_full_chambers D P.sameAnchor P.chart P.first P.split P.spheres
    _ P.left_regular _ P.right_regular
  have transfer {A B X Y : Set Space} (left : AmbientIsotopic A X) (right : AmbientIsotopic B Y)
      (status : IsUnknot X ↔ IsUnknot Y) : IsUnknot A ↔ IsUnknot B :=
    ⟨fun u => right.trans (status.mp (left.symm.trans u)),fun u => left.trans (status.mpr (right.symm.trans u))⟩
  rcases P.identifies with ⟨l,r⟩ | ⟨l,r⟩
  · exact transfer l r cmp
  · exact (transfer l r cmp).symm

noncomputable def NondevelopableOrdinarySwitches : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
    Selected K a t i → Facts .nondevelopable K a t i →
    ∃ (F : WallData K a t) (P : F.ProtectedCube), ∀ j : Fin P.index.m,
      Nonempty (OrdinarySwitchRealization K a (P.resolve (before P.color (P.color j) j))
        (P.resolve (after P.color (P.color j) j)))

theorem nondevelopable_supply_of_ordinary_switches (realized : NondevelopableOrdinarySwitches) :
    NondevelopableStatusSupply := by
  apply status_supply_of_physical_switches
  intro K a t i knotted noHex selected facts
  obtain ⟨D,_,_⟩ := nondevelopable_data facts
  obtain ⟨F,P,all⟩ := realized K a t i knotted noHex selected facts
  exact ⟨F,P,fun j => (all j).some.same_status D⟩

structure StationaryWindowFamily (K : AnalyticKnot) (a t η : ℝ) where
  left : ℝ
  right : ℝ
  left_near : left ∈ Ioo (t-η) t
  right_near : right ∈ Ioo t (t+η)
  n : ℕ
  R : (Fin n → Bool) → Set Space
  u : Fin n → Bool
  v : Fin n → Bool
  w : Fin n → Bool
  left_knot : AmbientIsotopic (shortcut K a left) (R u)
  right_knot : AmbientIsotopic (shortcut K a right) (R v)
  crossing : ∀ (j : Fin n) (x y : Fin n → Bool), x j ≠ y j →
    (∀ k, k ≠ j → x k = y k) → (∀ k, x k ≠ w k → k ≠ j → j.val < k.val) →
    Nonempty (OrdinarySwitchRealization K a (R x) (R y))

theorem StationaryWindowFamily.packet {η : ℝ} (P : StationaryWindowFamily K a t η)
    (D : ContactRuling K a t) : Nonempty (StationaryPacket K a t η) :=
  ⟨⟨P.left,P.right,P.left_near,P.right_near,P.n,P.R,P.u,P.v,P.w,P.left_knot,P.right_knot,
    fun j x y diff other order => (P.crossing j x y diff other order).some.same_status D⟩⟩

noncomputable def StationaryOrdinaryWindows : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
    Selected K a t i → SiteCondition .developableNonfocal K a t i → Facts .developableNonfocal K a t i →
    ∀ η > 0, Nonempty (StationaryWindowFamily K a t η)

theorem stationary_supply_of_ordinary_windows (realized : StationaryOrdinaryWindows) :
    StationaryChartSupply Facts := by
  intro K a t i knotted noHex selected sites facts
  obtain ⟨D,_,_⟩ := stationary_data facts
  exact stationaryCharts_of_packets fun η hp =>
    (realized K a t i knotted noHex selected sites facts η hp).some.packet D

theorem manuscript_of_physical_windows_and_moving_geometry (nondevelopable : NondevelopableOrdinarySwitches)
    (stationary : StationaryOrdinaryWindows) (moving : RemainingMovingSupply) :
    Trefoil.Manuscript.ManuscriptClaim :=
  manuscript_of_three_comparison_supplies (nondevelopable_supply_of_ordinary_switches nondevelopable)
    (stationary_supply_of_ordinary_windows stationary) (moving_focus_exclusion_of_remaining moving).1

end
end Trefoil.OneHole.Extraction.ProofBlocks
