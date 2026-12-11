import TrexagonCompat
import StationaryApexTransverse
import RegularSourceGraphs
import SingleContactPhysicalSmoothing

namespace Trefoil.Cone
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

theorem LateralHit.source_at {K : AnalyticKnot} {t x p : ℝ}
    (G : LateralHit K t x p) : K.curve t= !₂[x,0,0] := by
  have fact := G.germ.self_of_nhds
  ext j
  fin_cases j
  · exact G.level
  · simpa using! fact.1
  · simpa using! fact.2

theorem ApexHit.source_at {K : AnalyticKnot} {t p : ℝ}
    (P : ApexHit K t p) : K.curve t= !₂[p,0,0] := by
  have fact := P.germ.self_of_nhds
  ext j
  fin_cases j
  · exact P.level
  · simpa using! fact.1
  · simpa using! fact.2

private theorem independent_axis {V : Space} {j : Fin 3}
    (off : j≠0) (nonzero : V j≠0) : LinearIndependent ℝ ![!₂[1,0,0],V] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have h := congrArg (fun X : Space => X j) eq
  have base : (![1,0,0] : Fin 3 → ℝ) j=0 := by fin_cases j <;> simp_all
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,base,mul_zero,zero_add] at h
  have second : k 1=0 := (mul_eq_zero.mp h).resolve_right nonzero
  have first := congrArg (fun X : Space => X 0) eq
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,second,zero_mul,add_zero] at first
  have first' : k 0=0 := by simpa using! first
  fin_cases i <;> assumption

theorem LateralHit.axis_independent {K : AnalyticKnot} {i x p : ℝ}
    (G : LateralHit K i x p) : LinearIndependent ℝ ![!₂[1,0,0],deriv K.curve i] := by
  let Y : Space →L[ℝ] ℝ := EuclideanSpace.proj 1
  have kd := (K.analytic i trivial).differentiableAt.hasDerivAt
  have yd : HasDerivAt (fun s => K.curve s 1) (deriv K.curve i 1) i :=
    Y.hasFDerivAt.comp_hasDerivAt i kd
  have value := yd.unique G.hasDerivAt_transverse
  exact independent_axis (j:=1) (by decide) (value ▸ G.transverse)

theorem ApexHit.axis_independent {K : AnalyticKnot} {i p : ℝ}
    (P : ApexHit K i p) : LinearIndependent ℝ ![!₂[1,0,0],deriv K.curve i] := by
  let Z : Space →L[ℝ] ℝ := EuclideanSpace.proj 2
  have kd := (K.analytic i trivial).differentiableAt.hasDerivAt
  have zd : HasDerivAt (fun s => K.curve s 2) (deriv K.curve i 2) i :=
    Z.hasFDerivAt.comp_hasDerivAt i kd
  have value := zd.unique P.hasDerivAt_vertical
  exact independent_axis (j:=2) (by decide) (value ▸ P.exits)

theorem stationary_endpoint_single_physical_smoothing
    {K : AnalyticKnot} {a t i x : ℝ}
    (anchor : K.curve a=0) (P : ApexHit K t 1) (G : LateralHit K i x 1)
    (order : a < i ∧ i < t ∧ t < a+1) (hx : x∈Ioo (0:ℝ) 1)
    (single : ∀ j∈physicalSites K a t, j=i)
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ∃ (C : Tangle.MarkedCrossingChart E.toCrossingWindow) (H : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        ∀ᶠ s in 𝓝 E.b,
          MapsTo H (range (C.smoothingCircle s false)) (ball 0 r) ∧
          MapsTo H (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ ∧
          (s≠E.b → Tangle.bandSmoothing (C.box s ∘ Tangle.chordBand (C.height s)) (E.D.family s)=
            C.componentTrace s false ∪ C.componentTrace s true) := by
  have site : i∈physicalSites K a t := by
    refine ⟨⟨order.1,order.2.1⟩,x,hx,?_⟩
    rw [G.source_at,anchor,P.source_at]
    ext j
    fin_cases j <;> simp [edge,PiLp.add_apply,PiLp.smul_apply]
  have axis : K.curve t-K.curve a= !₂[1,0,0] := by rw [anchor,P.source_at,sub_zero]
  exact localized_single_physical_smoothing_neighborhood K order.2.2 site single exposed
    (axis ▸ G.axis_independent) (axis ▸ P.axis_independent) noHexagon

theorem stationary_interior_single_physical_smoothing
    {K : AnalyticKnot} {a t c p : ℝ}
    (anchor : K.curve a=0) (D : LateralHit K t 1 p) (P : ApexHit K c p)
    (order : a < c ∧ c < t ∧ t < a+1) (hp : p∈Ioo (0:ℝ) 1)
    (single : ∀ j∈physicalSites K a t, j=c)
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t c ε E →
      ∃ (C : Tangle.MarkedCrossingChart E.toCrossingWindow) (H : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        ∀ᶠ s in 𝓝 E.b,
          MapsTo H (range (C.smoothingCircle s false)) (ball 0 r) ∧
          MapsTo H (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ ∧
          (s≠E.b → Tangle.bandSmoothing (C.box s ∘ Tangle.chordBand (C.height s)) (E.D.family s)=
            C.componentTrace s false ∪ C.componentTrace s true) := by
  have site : c∈physicalSites K a t := by
    refine ⟨⟨order.1,order.2.1⟩,p,hp,?_⟩
    rw [P.source_at,anchor,D.source_at]
    ext j
    fin_cases j <;> simp [edge,PiLp.add_apply,PiLp.smul_apply]
  have axis : K.curve t-K.curve a= !₂[1,0,0] := by rw [anchor,D.source_at,sub_zero]
  exact localized_single_physical_smoothing_neighborhood K order.2.2 site single exposed
    (axis ▸ P.axis_independent) (axis ▸ D.axis_independent) noHexagon

end
end Trefoil.Cone
