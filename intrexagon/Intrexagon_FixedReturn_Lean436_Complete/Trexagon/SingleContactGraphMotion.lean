import TrexagonCompat
import PrivateGraphMotion

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem localized_single_private_graph_motion (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀j∈physicalSites K a t,j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ε>0,∀E : Event K,LocalizedLoss K a t i ε E →
      ∀d∈Ioo (0:ℝ) 1,∃δ>0,
      ∀ᶠp : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)),
        ∃ (H : Time → Space ≃ₜ Space) (J : Space ≃L[ℝ] Space),
          Continuous (fun z : Time×Space => H z.1 z.2) ∧
          Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧
          (∀x,H 0 x=x) ∧
          H 1 '' closedArc K E.a (E.D.cut i).1=closedArc K p.1.1 p.1.2 ∧
          H 1 '' closedArc K (E.D.cut i).2 E.b=closedArc K p.2.1 p.2.2 ∧
          (∀q∈Icc (0:ℝ) 1,
            H 1 (edge (K.curve E.a) (K.curve E.b) q)=edge (K.curve p.1.1) (K.curve p.2.2) q) ∧
          J (K.curve E.b-K.curve E.a)=K.curve p.2.2-K.curve p.1.1 ∧
          (∀x∈ball (edge (K.curve E.a) (K.curve E.b) d) δ,
            H 1 x=H 1 (edge (K.curve E.a) (K.curve E.b) d)+
              J (x-edge (K.curve E.a) (K.curve E.b) d)) := by
  obtain ⟨e,ep,loops⟩ := localized_single_original_loops_geometry K span site single exposed active moving
  obtain ⟨f,fp,angles⟩ := localized_private_graph_tangents K span site exposed active moving
  refine ⟨min e f,lt_min ep fp,?_⟩
  intro E loc d hd
  obtain ⟨sL,sR,apart⟩ := loops E (loc.mono (min_le_left e f))
  obtain ⟨aA,rA,aL,aR,aB,rB⟩ := angles E (loc.mono (min_le_right e f))
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
  have short := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  obtain ⟨_,v,hv,w,_,hit⟩ := loc.active.2
  obtain ⟨offL,offR⟩ := crossing_endpoints_off_return_line hv hit
    (E.D.transverse i loc.active.1 E.b loc.active.2)
  have incidence := localized_private_return_incidence loc
  obtain ⟨C,C1,bounds⟩ := GraphMotion.private_graph_separation K al (li.trans ir) rb short
    sL sR apart aA aL aR aB rA rB offL offR incidence
  have ab := al.trans ((li.trans ir).trans rb)
  apply GraphMotion.private_graph_motion_of_separation K al rb
    (curve_distinct_short K ab short).symm C1 bounds hd
  rintro (left|right)
  · exact hd.1.ne' ((incidence d (Ioo_subset_Icc_self hd)).1 left)
  · exact hd.2.ne ((incidence d (Ioo_subset_Icc_self hd)).2 right)

end
end Trefoil.OneHole.Extraction
