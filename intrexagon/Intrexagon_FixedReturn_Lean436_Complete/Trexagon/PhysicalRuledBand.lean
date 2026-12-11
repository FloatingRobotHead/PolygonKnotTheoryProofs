import TrexagonCompat
import ActualBandNarrowing

namespace Trefoil.Tangle
open Set Filter
open scoped Topology
noncomputable section

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

theorem physicalBand_eq_between_rails (geometry : C.SmoothGeometry)
    (s : ℝ) (z u : Time) :
    (C.box s ∘ chordBand (C.height s)) (z,u)=
      edge (C.box s (z.val,0))
        (C.box s (z.val,crossingStrand (C.height s) z)) u.val := by
  simpa [chordBand,Complex.real_smul] using!
    geometry.widthAffine s z.val (crossingStrand (C.height s) z) u.val

theorem physicalBand_bilinear (geometry : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝 E.b, ∀ z u : Time,
      (C.box s ∘ chordBand (C.height s)) (z,u)=
        edge
          (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
            (C.v+C.shift s+C.radius*(1-2*z.val)))
          (edge (K.curve E.a) (K.curve s)
            ((C.w+C.radius*(1-2*z.val))/C.scale s)) u.val := by
  filter_upwards [C.marks] with s marks
  intro z u
  rw [C.physicalBand_eq_between_rails geometry s z u,
    (marks z).2.2.1,(marks z).2.2.2]

theorem physicalBand_rails_straight (geometry : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝 E.b, ∀ z u : Time,
      (C.box s ∘ chordBand (C.height s)) (z,u)=
        edge ((C.box s ∘ chordBand (C.height s)) (0,u))
          ((C.box s ∘ chordBand (C.height s)) (1,u)) z.val := by
  filter_upwards [C.physicalBand_bilinear geometry] with s formula
  intro z u
  rw [formula z u,formula 0 u,formula 1 u]
  dsimp [edge]
  module

theorem narrowBand_rails_straight (geometry : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝 E.b, ∀ q z u : Time,
      narrowBand (C.box s ∘ chordBand (C.height s)) q (z,u)=
        edge (narrowBand (C.box s ∘ chordBand (C.height s)) q (0,u))
          (narrowBand (C.box s ∘ chordBand (C.height s)) q (1,u)) z.val := by
  filter_upwards [C.physicalBand_rails_straight geometry] with s straight
  intro q z u
  exact straight z (raisedWidth q u)

theorem physicalBand_rail_range (geometry : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝 E.b, ∀ u : Time,
      bandRail (C.box s ∘ chordBand (C.height s)) u=
        edge ((C.box s ∘ chordBand (C.height s)) (0,u))
          ((C.box s ∘ chordBand (C.height s)) (1,u)) '' Icc 0 1 := by
  filter_upwards [C.physicalBand_rails_straight geometry] with s straight
  intro u
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,(straight z u).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,straight ⟨z,hz⟩ u⟩

end MarkedCrossingChart

theorem actual_narrowed_band_full_twist {k m : ℝ} (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1}) (q : Time) :
    ∃ L : C(Time,ℂ), L 0=0 ∧ L 1=2 * Real.pi * Complex.I ∧
      ∀ z u : Time, Complex.exp (L z)*(chordBand k (z,raisedWidth q u)).2=
        (chordBand m (z,raisedWidth q u)).2 := by
  obtain ⟨L,left,right,turn⟩ := actual_band_full_twist sk sm lo hi
  exact ⟨L,left,right,fun z u => turn z (raisedWidth q u)⟩

end
end Trefoil.Tangle
