import TrexagonCompat
import Trefoil.PrivateCutCrossing
import Trefoil.ClassifiedLoss

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

theorem isolated_loss_has_no_good_plane (K : AnalyticKnot) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (ruling : ContactRuling K a t) (moving : EndpointHeight K a t) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      ¬∃ G : GoodCut K, G.normal (K.curve E.a)=G.level ∧
        G.normal (K.curve (E.D.cut i).1)=G.level ∧
        G.normal (K.curve (E.D.cut i).2)=G.level ∧ G.normal (K.curve E.b)=G.level := by
  obtain ⟨ε,hε,windows⟩ := single_site_straightening K span site single exposed
    (.inr (ruling.fans i ⟨site.1.1,site.1.2.trans span⟩)) moving
  refine ⟨ε,hε,?_⟩
  intro E loc
  rintro ⟨G,ga,gl,gr,gb⟩
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  have rb := rL.trans (Lp.trans pb)
  have short := bq.trans (qR.trans Ra)
  have interval : E.b∈Ioo E.a (E.a+1) := ⟨aL.trans (Lp.trans pb),short⟩
  have fans : ∀ s∈Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a s) := by
    rw [show E.a=a from loc.anchor]; exact ruling.fans
  obtain ⟨fan⟩ := fans _ interval
  have only (j : ℝ) (hj : j∈E.D.sites) := single j ((loc.sites j).mp hj)
  obtain ⟨v,hv,w,hw,hit,clear,_⟩ := windows E.toCrossingWindow loc
  have tr := E.D.transverse i loc.active.1 E.b loc.active.2
  have raw : PrivateCut K E.a (E.D.cut i).1 (E.D.cut i).2 E.b G :=
    ⟨⟨al,li.trans ir,rb,short⟩,⟨ga,gl,gr,gb⟩,⟨v,hv,w,hw,hit⟩,tr,
      simple_of_good_hits G al (by linarith) ga gl,simple_of_good_hits G rb (by linarith) gr gb,
      private_loops_disjoint G al (li.trans ir) rb short ga gl gr gb hv hw hit tr⟩
  apply Event.no_crossing_isotopy E
  apply crossing_of_exact_private_cut (E:=E.toCrossingWindow) fan noHex only raw
  intro v' hv' w' hw'
  dsimp only
  intro hit' h hh
  obtain ⟨Y,unique,_⟩ := E.crossing
  have common {k z : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hz : z∈Ioo (0:ℝ) 1)
      (eq : edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) k =
        edge (K.curve E.a) (K.curve E.b) z) :
      edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) k = Y := by
    apply mem_singleton_iff.mp
    rw [←unique]
    exact ⟨mem_iUnion₂.mpr ⟨i,loc.active.1,k,Ioo_subset_Icc_self hk,rfl⟩,z,Ioo_subset_Icc_self hz,eq.symm⟩
  have same := (common hv' hw' hit').trans (common hv hw hit).symm
  dsimp only at clear ⊢
  rw [same]
  exact (clear h h hh.2).mono_left (union_subset_union subset_union_left subset_union_left)

end
end Trefoil.OneHole.Extraction
