import TrexagonCompat
import PhysicalRuledBand

namespace Trefoil.Tangle.MarkedCrossingChart.SmoothGeometry
open Set Filter
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {E : OneHole.Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    (geometry : C.SmoothGeometry)

noncomputable def normalLinear (s : ℝ) : (ℝ × ℂ) ≃L[ℝ] Space :=
  (Classical.choose geometry.linearNormal) s

theorem normalLinear_formula (s z : ℝ) (y : ℂ) :
    C.box s (z,y)=C.box s (1/2,0)+geometry.normalLinear s
      (z-1/2,meridianShear (2*C.height s*(1-2*z)) y) :=
  (Classical.choose_spec geometry.linearNormal).2.2 s z y

theorem normalLinear_box (s z : ℝ) (y : ℂ) :
    (geometry.normalLinear s).symm (C.box s (z,y)-C.box s (1/2,0))=
      (z-1/2,meridianShear (2*C.height s*(1-2*z)) y) := by
  rw [geometry.normalLinear_formula,add_sub_cancel_left]
  exact (geometry.normalLinear s).symm_apply_apply _

theorem normalLinear_continuous :
    Continuous (fun p : ℝ × (ℝ × ℂ) => geometry.normalLinear p.1 p.2) :=
  (Classical.choose_spec geometry.linearNormal).1

theorem normalLinear_symm_continuous :
    Continuous (fun p : ℝ × Space => (geometry.normalLinear p.1).symm p.2) :=
  (Classical.choose_spec geometry.linearNormal).2.1

noncomputable def sphereLinear (s : ℝ) : Space ≃L[ℝ] Space :=
  (geometry.normalLinear s).symm.trans (alignReturnLinear.trans packLinear)

theorem sphereLinear_continuous :
    Continuous (fun p : ℝ × Space => geometry.sphereLinear p.1 p.2) :=
  packLinear.continuous.comp (alignReturnLinear.continuous.comp geometry.normalLinear_symm_continuous)

theorem sphereLinear_symm_continuous :
    Continuous (fun p : ℝ × Space => (geometry.sphereLinear p.1).symm p.2) :=
  geometry.normalLinear_continuous.comp (continuous_fst.prodMk
    (alignReturnLinear.symm.continuous.comp (packLinear.symm.continuous.comp continuous_snd)))

theorem sphereLinear_box (s z : ℝ) (y : ℂ) :
    geometry.sphereLinear s (C.box s (z,y)-C.box s (1/2,0))=
      Planar.pack (z-1/2)
        (meridianShear (2*C.height s*(1-2*z)) y+((z-1/2:ℝ):ℂ)) := by
  change packLinear (alignReturnLinear
    ((geometry.normalLinear s).symm (C.box s (z,y)-C.box s (1/2,0))))=_
  rw [geometry.normalLinear_box]
  rfl

theorem sphereLinear_box_difference (s z w : ℝ) (y v : ℂ) :
    geometry.sphereLinear s (C.box s (z,y)-C.box s (w,v))=
      Planar.pack (z-w)
        (meridianShear (2*C.height s*(1-2*z)) y-
          meridianShear (2*C.height s*(1-2*w)) v+((z-w:ℝ):ℂ)) := by
  have sub : C.box s (z,y)-C.box s (w,v)=
      (C.box s (z,y)-C.box s (1/2,0))-(C.box s (w,v)-C.box s (1/2,0)) := by abel
  rw [sub,map_sub,geometry.sphereLinear_box,geometry.sphereLinear_box]
  ext i
  fin_cases i <;> simp [Planar.pack] <;> ring

theorem sphereLinear_fiber_difference (s z : ℝ) (y v : ℂ) :
    geometry.sphereLinear s (C.box s (z,y)-C.box s (z,v))=
      Planar.pack 0 (meridianShear (2*C.height s*(1-2*z)) (y-v)) := by
  rw [geometry.sphereLinear_box_difference]
  simp only [sub_self,Complex.ofReal_zero,add_zero,map_sub]

theorem front_coordinate (s : ℝ) (x : Space) :
    ((C.box s).symm x).1=
      1/2+(geometry.sphereLinear s (x-C.box s (1/2,0))) 0 := by
  obtain ⟨⟨z,y⟩,rfl⟩ := (C.box s).surjective x
  rw [Homeomorph.symm_apply_apply,geometry.sphereLinear_box]
  simp only [Planar.pack_zero]
  ring

noncomputable def frontCovector (s : ℝ) : Space →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp (geometry.sphereLinear s).toContinuousLinearMap

theorem front_covector_formula (s : ℝ) (x : Space) :
    ((C.box s).symm x).1=((C.box s).symm 0).1+geometry.frontCovector s x := by
  rw [geometry.front_coordinate s x,geometry.front_coordinate s 0]
  change 1/2+(geometry.sphereLinear s (x-C.box s (1/2,0))) 0=
    1/2+(geometry.sphereLinear s (0-C.box s (1/2,0))) 0+geometry.sphereLinear s x 0
  simp only [map_sub,map_zero,PiLp.sub_apply,PiLp.zero_apply]
  ring

theorem frontCovector_ne_zero (s : ℝ) : geometry.frontCovector s≠0 := by
  intro zero
  let v := (geometry.sphereLinear s).symm (Planar.pack 1 0)
  have value : geometry.frontCovector s v=1 := by
    change geometry.sphereLinear s ((geometry.sphereLinear s).symm (Planar.pack 1 0)) 0=1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [zero] at value
  norm_num at value

theorem sphereLinear_band (s : ℝ) (z z₀ u : Time) :
    geometry.sphereLinear s
      ((C.box s ∘ chordBand (C.height s)) (z,u)-
        (C.box s ∘ chordBand (C.height s)) (z₀,1))=
      Planar.pack (z.val-z₀.val)
        ((u.val-1:ℝ) • (⟨1/2-z.val,C.height s⟩ : ℂ)) := by
  change geometry.sphereLinear s
    (C.box s (z.val,(u:ℂ)*crossingStrand (C.height s) z)-
      C.box s (z₀.val,(1:ℂ)*crossingStrand (C.height s) z₀))=_
  rw [one_mul,geometry.sphereLinear_box_difference]
  ext i
  fin_cases i <;> simp [Planar.pack,crossingStrand,Complex.real_smul] <;> ring

theorem sphereLinear_return_difference (s : ℝ) (z z₀ : Time) :
    geometry.sphereLinear s
      (C.box s (z.val,crossingStrand (C.height s) z)-
        C.box s (z₀.val,crossingStrand (C.height s) z₀))=
      Planar.pack (z.val-z₀.val) 0 := by
  simpa [chordBand] using! geometry.sphereLinear_band s z z₀ 1

theorem sphereLinear_narrowBand (s : ℝ) (q z z₀ u : Time) :
    geometry.sphereLinear s
      (narrowBand (C.box s ∘ chordBand (C.height s)) q (z,u)-
        (C.box s ∘ chordBand (C.height s)) (z₀,1))=
      Planar.pack (z.val-z₀.val)
        (((raisedWidth q u).val-1:ℝ) • (⟨1/2-z.val,C.height s⟩ : ℂ)) :=
  geometry.sphereLinear_band s z z₀ (raisedWidth q u)

end
end Trefoil.Tangle.MarkedCrossingChart.SmoothGeometry
