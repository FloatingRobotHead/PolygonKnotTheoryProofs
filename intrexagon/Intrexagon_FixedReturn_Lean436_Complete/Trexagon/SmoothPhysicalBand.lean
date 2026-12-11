import TrexagonCompat
import SmoothMarkedChordEvent
import PhysicalBandNarrow

namespace Trefoil.Tangle
open Set
open scoped Topology
noncomputable section

noncomputable def chordBandExtension (k : ℝ) (p : ℝ × ℝ) : ℝ × ℂ :=
  (p.1, (p.2:ℂ) * ⟨(1-2*p.1)/2,k*(1-(1-2*p.1)^2)⟩)

@[simp] theorem chordBandExtension_time (k : ℝ) (p : Time × Time) :
    chordBandExtension k (p.1.val,p.2.val)=chordBand k p := rfl

theorem chordBandExtension_smooth (k : ℝ) : ContDiff ℝ 1 (chordBandExtension k) := by
  apply ContDiff.prodMk
  · exact contDiff_fst
  · change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
      (fun p : ℝ × ℝ => (p.2*((1-2*p.1)/2)-0*(k*(1-(1-2*p.1)^2)),
        p.2*(k*(1-(1-2*p.1)^2))+0*((1-2*p.1)/2))))
    apply Complex.equivRealProdCLM.symm.contDiff.comp
    simp only [div_eq_mul_inv]
    fun_prop

noncomputable def physicalBandExtension (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) : ℝ × ℝ → Space :=
  box ∘ chordBandExtension k

theorem physicalBandExtension_smooth (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ)
    (smooth : ContDiff ℝ 1 box) : ContDiff ℝ 1 (physicalBandExtension box k) :=
  smooth.comp (chordBandExtension_smooth k)

@[simp] theorem physicalBandExtension_time (box : (ℝ × ℂ) ≃ₜ Space)
    (k : ℝ) (p : Time × Time) :
    physicalBandExtension box k (p.1.val,p.2.val)=box (chordBand k p) := rfl

noncomputable def reversedPhysicalBandExtension (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ)
    (p : ℝ × ℝ) : Space := physicalBandExtension box k (1-p.1,p.2)

theorem reversedPhysicalBandExtension_smooth (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ)
    (smooth : ContDiff ℝ 1 box) : ContDiff ℝ 1 (reversedPhysicalBandExtension box k) := by
  exact (physicalBandExtension_smooth box k smooth).comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

theorem reversedPhysicalBandExtension_top {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) {s : ℝ}
    (marks : ∀ z : Time,
      let i' := C.v+C.shift s+C.radius*(1-2*(z:ℝ))
      let w' := (C.w+C.radius*(1-2*(z:ℝ)))/C.scale s
      i'∈Ioo (0:ℝ) 1 ∧ w'∈Ioo (0:ℝ) 1 ∧
      C.box s (z.val,0)=edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) i' ∧
      C.box s (z.val,crossingStrand (C.height s) z)=edge (K.curve E.a) (K.curve s) w')
    (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
    reversedPhysicalBandExtension (C.box s) (C.height s) (z,1)=
      edge (K.curve E.a) (K.curve s)
        ((C.w-C.radius)/C.scale s+(2*C.radius/C.scale s)*z) := by
  let z' : Time := ⟨1-z,by constructor <;> linarith [hz.1,hz.2]⟩
  have given := (marks z').2.2.2
  have eq : (C.w+C.radius*(1-2*(z':ℝ)))/C.scale s=
      (C.w-C.radius)/C.scale s+(2*C.radius/C.scale s)*z := by dsimp [z']; ring
  rw [eq] at given
  simpa [reversedPhysicalBandExtension,physicalBandExtension,chordBandExtension,
    crossingStrand,z',Function.comp_def] using given

end
end Trefoil.Tangle
