import TrexagonCompat
import FocusPhysicalTrace
import MarkedChordSplitNeighborhood
import SplitnessTransfer

noncomputable section
namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology

variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def centralPrivateTrace (e : Bool) : Set Space :=
  (if e then E.D.editedSource '' Icc (E.D.cut C.i).2 E.b
    else E.D.editedSource '' Icc E.a (E.D.cut C.i).1) ∪
    edge (if e then K.curve E.b else K.curve E.a)
      (if e then K.curve (E.D.cut C.i).2 else K.curve (E.D.cut C.i).1) '' Icc 0 1

private theorem corner_terminal (X A B : Space) :
    cornerArc X A B 1 '' Icc (-1:ℝ) 1=edge A B '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(1+x)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩,
      (corner_straight X A B hx).symm⟩
  · rintro ⟨k,hk,rfl⟩
    have hx : 2*k-1∈Icc (-1:ℝ) 1 := ⟨by linarith [hk.1],by linarith [hk.2]⟩
    exact ⟨2*k-1,hx,by rw [corner_straight X A B hx,
      show (1+(2*k-1))/2=k by ring]⟩

theorem centralBalancedTrace_terminal (e : Bool) :
    C.centralBalancedTrace 1 e=C.centralPrivateTrace e := by
  simp only [centralBalancedTrace,centralPrivateTrace,corner_terminal]

theorem central_private_split_near_terminal
    (split : SphereSeparated (C.centralPrivateTrace false) (C.centralPrivateTrace true)) :
    ∀ᶠ u in 𝓝 (1:ℝ),
      SphereSeparated (C.centralBalancedTrace u false) (C.centralBalancedTrace u true) := by
  have atOne : SphereSeparated (C.centralBalancedTrace 1 false) (C.centralBalancedTrace 1 true) := by
    simpa only [C.centralBalancedTrace_terminal] using! split
  exact OneHole.split_near_truncation
    (E.D.editedSource '' Icc E.a (E.D.cut C.i).1)
    (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b)
    (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v)
    (K.curve E.a) (K.curve E.b)
    (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) atOne

theorem central_smoothing_split_of_private_closures
    (caps : ∀ (e : Bool) (t : Time), C.endCap E.b (face e) t =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (t : ℝ))
    (split : SphereSeparated (C.centralPrivateTrace false) (C.centralPrivateTrace true))
    (clear : ∀ u∈Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior) :
    SphereSeparated (C.componentTrace E.b false) (C.componentTrace E.b true) := by
  have above : ∀ᶠ u in 𝓝[<] (1:ℝ), C.centralUpperFraction<u :=
    (eventually_gt_nhds C.central_fraction_interval.2.2).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ u in 𝓝[<] (1:ℝ), u<1 := self_mem_nhdsWithin
  have near := (C.central_private_split_near_terminal split).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  obtain ⟨u,⟨lower,upper⟩,atU⟩ := ((above.and below).and near).exists
  obtain ⟨H,_,_,_,_,_,images⟩ := C.central_smoothing_to_balanced caps lower.le
    C.centralEditedExterior_isCompact.isClosed (Subset.refl _) (clear u ⟨lower,upper⟩)
  obtain ⟨Q,r,rp,early,late⟩ := atU
  refine ⟨(H 1).trans Q,r,rp,?_,?_⟩
  · intro x hx
    exact early ((images false) ▸ mem_image_of_mem (H 1) hx)
  · intro x hx
    exact late ((images true) ▸ mem_image_of_mem (H 1) hx)

theorem both_physical_smoothings_split_of_private_closures
    (caps : ∀ (e : Bool) (t : Time), C.endCap E.b (face e) t =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (t : ℝ))
    (split : SphereSeparated (C.centralPrivateTrace false) (C.centralPrivateTrace true))
    (clear : ∀ u∈Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior) :
    ∃ (Q : Space ≃ₜ Space) (r x y : ℝ), 0<r ∧ x∈Ioo E.p E.b ∧ y∈Ioo E.b E.q ∧
      IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
      ∀ s∈({x,y}:Set ℝ), MapsTo Q (C.componentTrace s false) (ball 0 r) ∧
        MapsTo Q (C.componentTrace s true) (closedBall 0 r)ᶜ ∧
        bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          C.componentTrace s false ∪ C.componentTrace s true :=
  C.same_sphere_on_both_resolutions (C.central_smoothing_split_of_private_closures caps split clear)

end Trefoil.Tangle.MarkedCrossingChart
