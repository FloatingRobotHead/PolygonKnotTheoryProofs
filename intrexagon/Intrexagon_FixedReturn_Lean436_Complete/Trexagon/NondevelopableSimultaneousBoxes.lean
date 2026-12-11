import TrexagonCompat
import NondevelopableCommonBoxes
import NondevelopablePrivateCuts
import CrossedCutsFirstOrder

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

noncomputable def RawCutGeometry (_F : WallData K a d) (i : ℝ) (cuts : ℝ → Space) (h : ℝ) : Prop :=
  a < cuts h 1-h ∧ cuts h 1-h < i ∧ i < cuts h 1+h ∧
    cuts h 1+h < cuts h 0 ∧ cuts h 0<a+1 ∧ cuts h 2∈Ioo (0:ℝ) 1 ∧
    edge (K.curve (cuts h 1-h)) (K.curve (cuts h 1+h)) (1/2)=
      edge (K.curve a) (K.curve (cuts h 0)) (cuts h 2) ∧
    LinearIndependent ℝ ![deriv K.curve (cuts h 0),
      K.curve (cuts h 1+h)-K.curve (cuts h 1-h),K.curve (cuts h 0)-K.curve a]

theorem first_order_private_cut_paths :
    ∃ cuts : ℝ → ℝ → Space,
      (∀ i∈physicalSites K a d, cuts i 0= !₂[d,i,F.x i]) ∧
      (∀ i∈physicalSites K a d, HasStrictDerivAt (cuts i) 0 0) ∧
      ∀ i∈physicalSites K a d, ∀ᶠ h in 𝓝[>] (0:ℝ), F.RawCutGeometry i (cuts i) h := by
  classical
  have one (i : ℝ) : ∃ cut : ℝ → Space, i∈physicalSites K a d →
      cut 0= !₂[d,i,F.x i] ∧ HasStrictDerivAt cut 0 0 ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ), F.RawCutGeometry i cut h := by
    by_cases hi : i∈physicalSites K a d
    · obtain ⟨cut,c0,dc,_,_,geometry⟩ := transverse_crossed_cuts_first_order K hi.1.1 hi.1.2
        F.turn (F.frac i hi) (F.hit i hi) (F.transverse hi)
      exact ⟨cut,fun _ => ⟨c0,dc,geometry⟩⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hi h)⟩
  choose cuts properties using one
  exact ⟨cuts,fun i hi => (properties i hi).1,fun i hi => (properties i hi).2.1,
    fun i hi => (properties i hi).2.2⟩

abbrev Site := {j : ℝ // j∈physicalSites K a d}

noncomputable def solidBox {j R : ℝ} {hj : j∈physicalSites K a d}
    {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
    (D : F.ChartedResolution j R hj A B bit side) : Set Space :=
  D.model.box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)

structure SimultaneousBoxes (L U : ℝ) (O : Site (K:=K) (a:=a) (d:=d) → Set Space) where
  cuts : ℝ → ℝ → Space
  zero : ∀ i∈physicalSites K a d, cuts i 0= !₂[d,i,F.x i]
  derivative : ∀ i∈physicalSites K a d, HasStrictDerivAt (cuts i) 0 0
  geometry : ∀ i∈physicalSites K a d, ∀ᶠ h in 𝓝[>] (0:ℝ), F.RawCutGeometry i (cuts i) h
  tolerance : Site (K:=K) (a:=a) (d:=d) → ℝ
  tolerance_pos : ∀ j, 0<tolerance j
  data : ∀ j : Site (K:=K) (a:=a) (d:=d), F.ChartedResolution j.val (tolerance j) j.property
    (fun _ => K.curve a) (fun h => K.curve (d+h)) (fun h => decide (0<h)) (𝓝[≠] 0)
  exhaustive : ∀ j, F.ExhaustiveSourceBox (data j) L U (O j)
  disjoint : Pairwise (fun i j => Disjoint (F.solidBox (data i)) (F.solidBox (data j)))
  accessible : ∀ (j : Site (K:=K) (a:=a) (d:=d)) (i : ℝ), i∈physicalSites K a d → i≠j.val →
    ∃ M : SpatialResolutionFamily K j.val (tolerance j)
      (F.privateReturnStart cuts i j.val) (F.privateReturnEnd cuts i j.val)
      (fun _ => F.color i) (𝓝[>] 0),
      M.box=(data j).model.box ∧ M.source=(data j).model.source ∧ M.first=(data j).model.first

theorem simultaneous_boxes {L U : ℝ} (short : U<L+1)
    (inside : ∀ j∈physicalSites K a d, j∈Ioo L U)
    (O : Site (K:=K) (a:=a) (d:=d) → Set Space)
    (openO : ∀ j, IsOpen (O j)) (centerO : ∀ j, K.curve j.val∈O j) :
    Nonempty (F.SimultaneousBoxes L U O) := by
  classical
  letI : Finite (Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  obtain ⟨W,rooms,apart,_⟩ := finite_source_trace_rooms K short
    (fun j : Site (K:=K) (a:=a) (d:=d) => j.val) Subtype.val_injective
    (fun j => Ioo_subset_Icc_self (inside j.val j.property))
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _) O openO centerO
  obtain ⟨cuts,c0,dc,geometry⟩ := F.first_order_private_cut_paths
  have one (j : Site (K:=K) (a:=a) (d:=d)) := F.common_exhaustive_site_box cuts j.property
    short (inside j.val j.property) (rooms j).1 (rooms j).2.1 c0 dc
  choose R Rp D properties accessible using one
  refine ⟨{
    cuts := cuts
    zero := c0
    derivative := dc
    geometry := geometry
    tolerance := R
    tolerance_pos := Rp
    data := D
    exhaustive := ?_
    disjoint := ?_
    accessible := accessible }⟩
  · intro j
    obtain ⟨sm,lo,hi,source,range,room,trace⟩ := properties j
    exact ⟨sm,lo,hi,source,range,room.trans (rooms j).2.2,trace⟩
  · intro i j ne
    exact (apart ne).mono (properties i).2.2.2.2.2.1 (properties j).2.2.2.2.2.1

end
end Trefoil.Nondevelopable.WallData
