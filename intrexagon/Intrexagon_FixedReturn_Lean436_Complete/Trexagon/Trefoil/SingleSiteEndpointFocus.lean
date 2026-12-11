import TrexagonCompat
import Trefoil.IntermediateSingleSite
import Trefoil.ClassifiedLoss

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology

theorem ContactRuling.outward_focus_of_no_height {K : AnalyticKnot} {a t : ℝ}
    (R : ContactRuling K a t) (exposed : Exposed K a) (turn : t∈Icc a (a+1))
    (bad : ¬EndpointHeight K a t) :
    ∃ (P : RegressionHit R.tracking) (coeff : ℝ), P.u=t ∧ P.z=1 ∧ 0<coeff ∧
      K.curve t-K.curve a=coeff • deriv K.curve t ∧ rulingDet K R.tracking.endpoint a=0 ∧
      (∀ᶠ s in 𝓝 a, P.branch.g s=R.tracking.endpoint s) ∧
      ∀ z, z≠1 → ¬FocalCoordinate K R.tracking.endpoint a z := by
  have dep := mt (endpointHeight_of_transverse (K:=K) (a:=a) (t:=t)) bad
  have parallel : ∃ k : ℝ, k • deriv K.curve t=K.curve t-K.curve a := by
    by_contra! n
    apply dep
    exact linearIndependent_fin2.mpr ⟨K.regular t,fun k h => n k h⟩
  obtain ⟨k,eq⟩ := parallel
  have pos : 0<k := by
    rcases lt_trichotomy k 0 with h|h|h
    · exact False.elim (bad (endpointHeight_of_inward_tangent h eq.symm))
    · rw [h,zero_smul] at eq
      exact False.elim (R.distinct (sub_eq_zero.mp eq.symm))
    · exact h
  have par : ∃ d : ℝ, deriv K.curve t=d • (K.curve t-K.curve a) :=
    ⟨k⁻¹,by rw [←eq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]⟩
  have on : K.curve t=edge (K.curve a) (K.curve t) 1 := by simp [edge]
  let T := R.tracking
  obtain ⟨g,h,ag,ah,src,atOne,speed,incidence,unique,tangent,vertex⟩ := T.branches t 1 on
  let B : TrackedHit T t 1 := ⟨g,h,ag,ah,src,atOne,incidence,speed,vertex,tangent⟩
  obtain ⟨frame⟩ := tangent_jet_frame K t (R.torsion t turn ⟨k,eq.symm⟩)
  obtain ⟨c,ac,nc,inc,sp,jet⟩ := B.regression exposed R.distinct frame par
  have foc := B.focal_of_parallel par
  let P : RegressionHit T := ⟨t,turn,1,one_ne_zero,on,foc,B,frame,c,ac,nc,inc,sp,jet⟩
  have ep : Tendsto (fun s : ℝ => (s,T.endpoint s)) (𝓝 a) (𝓝 (a,t)) := by
    simpa only [T.atAnchor] using! (continuousAt_id (x:=a)).prodMk T.analytic.continuousAt |>.tendsto
  refine ⟨P,k,rfl,rfl,pos,eq.symm,Classical.byContradiction (fun n => T.no_focus_of_rank_three n 1 foc),?_,
    fun z ne hz => ne (T.unique_focus R.anchor z 1 hz foc)⟩
  filter_upwards [ep unique] with s h
  exact (h.mp ⟨1,by simp [edge]⟩).symm

theorem classified_single_site_split_or_outward_focus {K : AnalyticKnot} {a t i : ℝ}
    (R : ContactRuling K a t) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬HasTrefoilHexagon K) (span : t<a+1)
    (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a) :
    (∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ∀ x y, ∀ p : IsolatedPassage E i t x y,
        ∃ (F : Slide.SourceFan K E.a p.center) (C : MarkedCrossingChart (p.window F))
          (S : Space ≃ₜ Space) (ρ : ℝ), C.i=i ∧ 0<ρ ∧
          ∀ᶠ s in 𝓝 p.center,
            MapsTo S (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
            MapsTo S (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
            (s≠p.center → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
              range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true))) ∨
    ∃ (P : RegressionHit R.tracking) (coeff : ℝ), P.u=t ∧ P.z=1 ∧ 0<coeff ∧
      K.curve t-K.curve a=coeff • deriv K.curve t ∧ rulingDet K R.tracking.endpoint a=0 ∧
      (∀ᶠ s in 𝓝 a, P.branch.g s=R.tracking.endpoint s) ∧
      ∀ u z, z≠1 → ∀ B : TrackedHit R.tracking u z,
        deriv B.g a≠0 ∧ ¬∃ k : ℝ, deriv K.curve u=k • (K.curve t-K.curve a) := by
  by_cases h : EndpointHeight K a t
  · exact Or.inl (single_site_all_steps_split K knotted noHex span site single exposed R.fans h)
  obtain ⟨P,k,u,z,pos,eq,rank,tracking,unique⟩ := R.outward_focus_of_no_height exposed
    ⟨(site.1.1.trans site.1.2).le,span.le⟩ h
  exact Or.inr ⟨P,k,u,z,pos,eq,rank,tracking,fun _ j ne B => B.lateral (unique j ne)⟩

end Trefoil.OneHole.Extraction
