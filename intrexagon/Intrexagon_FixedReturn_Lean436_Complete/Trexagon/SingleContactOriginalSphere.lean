import TrexagonCompat
import SingleContactGraphMotion
import PrivateGraphSphere

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem localized_single_original_sphere (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀j∈physicalSites K a t,j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ε>0,∀E : Event K,LocalizedLoss K a t i ε E →
      ∀ (L : Space ≃L[ℝ] Space) (d : ℝ),d∈Ioo (0:ℝ) 1 →
      ∃ (F : Space ≃ₜ Space) (R c δ : ℝ),0<R ∧ c∈Ioo (0:ℝ) 1 ∧ 0<δ ∧
        MapsTo F (closedArc K E.a (E.D.cut i).1) (ball 0 R) ∧
        MapsTo F (closedArc K (E.D.cut i).2 E.b) (closedBall 0 R)ᶜ ∧
        (F ⁻¹' sphere 0 R) ∩ (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)=
          {edge (K.curve E.a) (K.curve E.b) d} ∧
        (∀x∈ball (edge (K.curve E.a) (K.curve E.b) d) δ,
          F x=L (x-edge (K.curve E.a) (K.curve E.b) d)+
            c • L (K.curve E.b-K.curve E.a)) ∧
        R=c*‖L (K.curve E.b-K.curve E.a)‖ := by
  obtain ⟨ε,εp,motion⟩ := localized_single_private_graph_motion K span site single exposed active moving
  refine ⟨ε,εp,?_⟩
  intro E loc L d hd
  obtain ⟨δ,δp,near⟩ := motion E loc d hd
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
  have short := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  obtain ⟨_,v,hv,w,hw,hit⟩ := loc.active.2
  have frequent := private_cuts_accumulate E.nonplanar al (li.trans ir) rb short hv hw hit
    (E.D.transverse i loc.active.1 E.b loc.active.2)
  obtain ⟨p,⟨G,cut⟩,H,J,_,_,_,first,second,whole,direction,core⟩ :=
    (frequent.and_eventually near).exists
  exact cut.sphere_through_marked_graph noHexagon (H 1) J L first second whole direction hd δp core

end
end Trefoil.OneHole.Extraction
