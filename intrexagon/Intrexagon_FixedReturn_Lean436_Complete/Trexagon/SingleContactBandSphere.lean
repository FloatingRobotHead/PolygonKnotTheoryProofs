import TrexagonCompat
import SingleContactPhysicalSphereComplete
import ActualSphereFamily

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem localized_single_narrowed_band_spheres (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀j∈physicalSites K a t,j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) :
    ∃δ>0,∀E : Event K,LocalizedLoss K a t i δ E →
      ∀ (C : Tangle.MarkedCrossingChart E.toCrossingWindow),C.SmoothGeometry →
      ∃ (H : ℝ → Space ≃ₜ Space) (R : C(ℝ,ℝ)),
        Continuous (fun p : ℝ×Space => H p.1 p.2) ∧
        Continuous (fun p : ℝ×Space => (H p.1).symm p.2) ∧
        ∀ᶠs in 𝓝 E.b,0<R s ∧
          MapsTo (H s) (C.componentTrace s false) (ball 0 (R s)) ∧
          MapsTo (H s) (C.componentTrace s true) (closedBall 0 (R s))ᶜ ∧
          (s≠E.b → Tangle.bandSmoothing (C.box s ∘ Tangle.chordBand (C.height s)) (E.D.family s)=
            C.componentTrace s false ∪ C.componentTrace s true) ∧
          ∃q : Time,q.val<1 ∧ Nonempty (Tangle.SpanningSphereSection
            (Tangle.narrowBand (C.box s ∘ Tangle.chordBand (C.height s)) q) (H s) (R s)) := by
  obtain ⟨δ,δp,spheres⟩ := localized_single_physical_sphere K span site single exposed active moving noHexagon
  refine ⟨δ,δp,?_⟩
  intro E loc C geometry
  let L : ℝ → Space ≃L[ℝ] Space := fun _ => ContinuousLinearEquiv.refl ℝ Space
  have forward : Continuous (fun p : ℝ×Space => L p.1 p.2) := continuous_snd
  have inverse : Continuous (fun p : ℝ×Space => (L p.1).symm p.2) := continuous_snd
  obtain ⟨G,r,c,ε,rp,cp,εp,first,second,cross,patch,radius⟩ := spheres E loc C geometry (L E.b)
  obtain ⟨H,R,cf,ci,_,_,_,near⟩ := C.sphere_family_for_actual_narrowed_bands geometry
    L forward inverse G rp cp.1 εp first second cross patch radius
  exact ⟨H,R,cf,ci,near⟩

end
end Trefoil.OneHole.Extraction
