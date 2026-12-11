import Intrexagon.FixedReturn.SelectedResolutions
import Intrexagon.FixedReturn.StageAttachments
import Intrexagon.FixedReturn.ResolutionProfile
import Intrexagon.FixedReturn.LocalComparison
import Intrexagon.FixedReturn.PreparationCones

/-!+# Comparing the actual selected resolutions through the cleared separator

The fixed stage and the unchanged suffix combine into exactly the retained
early originals, the previously inserted chords, the whole untouched late
original arc, and the fixed return.  This identity connects the actual
source resolutions to the full physical traces used by the local comparison.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

namespace OrderedWindows

/-- Adjoining the current original suffix to the fixed stage restores the
whole late original arc without restoring any previously removed segment. -/
theorem fixedTrace_union_suffix {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (g : ℝ → Space) (i : Fin n) {d : ℝ} (hd : d∈Icc (W.left i) (W.right i)) :
    W.fixedTrace g i ∪ g '' Icc d (W.right i) =
      (W.earlyRetained g i ∪ W.previousChords g i.val) ∪ g '' Icc d f ∪ chordTrace g a f := by
  have params : W.retainedParams (i.val+1) = W.earlyParams i ∪ Icc (W.right i) f := by
    rw [←W.activeParams_right i]
    exact W.activeParams_early_late i (right_mem_Icc.mpr (W.order i).2.1.le)
  rw [fixedTrace,params,image_union,earlyRetained,
    ←Icc_union_Icc_eq_Icc hd.2 (W.order i).2.2.le,image_union]
  ext Y
  simp only [mem_union]
  tauto

end OrderedWindows

namespace PrivateStageGeometry

/-- The actual private-stage resolution is exactly the full physical trace
with only the active straight chord carrying the prescribed height bump. -/
theorem resolutionTrace_early_late
    {K : AnalyticKnot} {a f d amp : ℝ} {n : ℕ}
    {W : OrderedWindows a f n} {i : Fin n} (G : PrivateStageGeometry K W i)
    (hd : d∈Ioo (W.left i) (W.right i)) (χ : ℝ → ℝ) (N : Space)
    (support : Function.support χ ⊆
      Ioo (G.height (K.curve (W.left i))) (G.height (K.curve d))) :
    G.resolutionTrace d amp χ N =
      ((W.earlyRetained K.curve i ∪ W.previousChords K.curve i.val ∪ originalArc K d f) ∪
        seg (K.curve a) (K.curve f)) ∪
      heightBumpedChord G.height (K.curve (W.left i)) (K.curve d) N amp χ '' Icc (0:ℝ) 1 := by
  have split := G.coordinates.bumpedSourceTrace_split
    (Ioo_subset_Icc_self G.cut_interior) G.window_end hd.1 hd.2.le amp χ N support
  calc
    _ = (W.fixedTrace K.curve i ∪ K.curve '' Icc d (W.right i)) ∪
        heightBumpedChord G.height (K.curve (W.left i)) (K.curve d) N amp χ '' Icc (0:ℝ) 1 := by
      rw [resolutionTrace,split]
      ext Y
      simp only [mem_union]
      tauto
    _ = _ := by
      rw [W.fixedTrace_union_suffix K.curve i (Ioo_subset_Icc_self hd),chordTrace_eq_seg]
      rfl

end PrivateStageGeometry

namespace OrderedWindows

/-- An ordered private replacement process with opposite initial and final
knot statuses contains an original-source trefoil hexagon, provided the
already inserted chords have the stated geometric clearance at its actual
collision events.  The local resolutions and their comparison are both
constructed by the preceding geometric theorems. -/
theorem hasTrefoilHexagon_of_private_opposite
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (short : f<a+1)
    (geometry : ∀i:Fin n,PrivateStageGeometry K W i)
    (planes : ∀_i:Fin n,AnchoredGoodCut K a f)
    (hits : ∀i,(planes i).normal (K.curve (W.left i))=(planes i).level)
    (finished : ∀i,¬ChordReturnCollision K a (W.left i) f (W.right i))
    (opposite : (IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
      (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n)))
    (earlier_clear : ∀ (i:Fin n) (d v w:ℝ), d∈W.stageEvents K i →
      v∈Ioo (0:ℝ) 1 → w∈Ioo (0:ℝ) 1 →
      edge (K.curve (W.left i)) (K.curve d) v=edge (K.curve a) (K.curve f) w →
      Disjoint (W.previousChords K.curve i.val)
        (AlignedCut.sweep (K.curve f) (originalArc K d f) ∪
          triangleDisk (edge (K.curve (W.left i)) (K.curve d) v) (K.curve f) (K.curve d))) :
    HasTrefoilHexagon K := by
  by_contra noHex
  obtain ⟨i,d,N,v,w,event,cut,normalN,horizontal,hv,hw,crossing,uniform⟩ :=
    W.exists_selected_uniform_opposite_resolutions short geometry planes hits finished opposite
  have different : d≠W.right i := by
    intro eq
    exact finished i (eq ▸ event.2)
  have hd : d∈Ioo (W.left i) (W.right i) :=
    ⟨cut.order.2.1,lt_of_le_of_ne event.1.2 different⟩
  have regular : ¬contact K a f := (planes i).no_original_return_contact
    ((W.order i).1.trans ((W.order i).2.1.trans (W.order i).2.2)) short
  have cmem := Ioo_subset_Icc_self (geometry i).cut_interior
  have dmem : d∈Icc (geometry i).sourceLeft (geometry i).sourceRight :=
    (Icc_subset_Icc cmem.1 (geometry i).window_end.2) (Ioo_subset_Icc_self hd)
  have increasing : (geometry i).height (K.curve (W.left i))<(geometry i).height (K.curve d) :=
    (geometry i).height_increasing cmem dmem hd.1
  let P := edge (K.curve (W.left i)) (K.curve d) v
  obtain ⟨lower,upper,bound,window,positive,compare⟩ :=
    physical_resolutions_equivalent cut noHex (geometry i).height N
      (normalN.trans_ne one_ne_zero) increasing
      (W.compact_earlyRetained K.analytic.continuous i)
      (W.compact_previousChords K.curve i.val)
      (W.earlyRetained_subset_original K.curve i)
      ((geometry i).retained_early_active_attachment hd short regular)
      ((geometry i).original_late_active_attachment hd short regular)
      (earlier_clear i d v w event hv hw crossing) hv hw (rfl : P=_)
      (show P=edge (K.curve a) (K.curve f) w from crossing)
  have heightP : (geometry i).height P = (geometry i).height (K.curve (W.left i))+
      v*((geometry i).height (K.curve d)-(geometry i).height (K.curve (W.left i))) := by
    simp only [P,edge,map_add,map_smul,smul_eq_mul]
    ring
  have supportWindow : (geometry i).height (K.curve (W.left i))+
      v*((geometry i).height (K.curve d)-(geometry i).height (K.curve (W.left i)))∈
        Ioo lower upper := by
    rw [←heightP]
    exact window
  obtain ⟨χ,ampL,ampR,sourceL,sourceR,continuous,bounds,prefixSupport,requestedSupport,
    plateau,leftZero,rightZero,leftInterval,rightInterval,amplitudes,leftSmall,rightSmall,
    statuses,leftMotion,rightMotion,leftOutside,rightOutside,atBump⟩ :=
    uniform 1 lower upper bound zero_lt_one supportWindow positive
  have plateauP : χ ((geometry i).height P)=1 := by rw [heightP]; exact plateau
  have nonzeroL : ampL≠0 := by
    intro eq
    rw [eq,zero_mul] at amplitudes
    exact lt_irrefl _ amplitudes
  have nonzeroR : ampR≠0 := by
    intro eq
    rw [eq,mul_zero] at amplitudes
    exact lt_irrefl _ amplitudes
  have comparison := compare χ continuous bounds requestedSupport plateauP
    ampL ampR nonzeroL nonzeroR leftSmall rightSmall
  rw [←(geometry i).resolutionTrace_early_late (amp:=ampL) hd χ N prefixSupport,
    ←(geometry i).resolutionTrace_early_late (amp:=ampR) hd χ N prefixSupport] at comparison
  rcases statuses with ⟨left,right⟩ | ⟨left,right⟩
  · exact right (comparison.symm.trans left)
  · exact left (comparison.trans right)

end OrderedWindows

/-- For sufficiently small source windows around actual exposed contacts,
the earlier-chord clearance is automatic.  The common budget is chosen
before the nearby fixed return and before the ordered window endpoints.
Actual private stage geometries, anchored planes, and the change of knot
status then force an original-source trefoil hexagon. -/
theorem contact_windows_private_opposite
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    {a t : ℝ} (exposed : Exposed K a) (short : t<a+1)
    (C : Intrexagon.ContactWindows K a t) :
    ∃ η>0, η≤C.radius ∧ η≤C.terminalRadius ∧
      ∀ f : ℝ, |f-t|<η → ¬contact K a f →
        (Intrexagon.obstructedSecants K f).Countable →
      ∀ (n : ℕ) (W : OrderedWindows a f n) (site : Fin n → ℝ),
        (∀i,site i∈physicalSites K a t) → StrictMono site →
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) →
        (∀i,¬SupportedWindow K a f (site i-C.radius) (site i+C.radius)) →
      ∀ (geometry : ∀i:Fin n,PrivateStageGeometry K W i)
        (planes : ∀_i:Fin n,AnchoredGoodCut K a f),
        (∀i,(planes i).normal (K.curve (W.left i))=(planes i).level) →
        (∀i,¬ChordReturnCollision K a (W.left i) f (W.right i)) →
        ((IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
          (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) →
        HasTrefoilHexagon K := by
  by_cases hexagon : HasTrefoilHexagon K
  · refine ⟨min C.radius C.terminalRadius,
      lt_min C.positiveRadius C.positiveTerminalRadius,min_le_left _ _,min_le_right _ _,?_⟩
    intro f hf regular countable n W site physical ordered close unsupported geometry planes hits finished opposite
    exact hexagon
  · obtain ⟨η,positive,smallWindow,smallReturn,protect⟩ :=
      contact_windows_protect_previous_chords K nonplanar hexagon exposed short C
    refine ⟨η,positive,smallWindow,smallReturn,?_⟩
    intro f hf regular countable n W site physical ordered close unsupported geometry planes hits finished opposite
    have near : |f-t|<C.terminalRadius := hf.trans_le smallReturn
    apply W.hasTrefoilHexagon_of_private_opposite (C.nearReturn f near).1.2
      geometry planes hits finished opposite
    intro i d v w event hv hw crossing
    exact protect f hf regular countable n W site physical ordered close unsupported i d event.1
      (edge (K.curve (W.left i)) (K.curve d) v) ⟨v,Ioo_subset_Icc_self hv,rfl⟩
end
end Trefoil.FixedReturn
