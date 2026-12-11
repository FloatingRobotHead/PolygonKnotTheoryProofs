import TrexagonCompat
import Trefoil.SpectatorIntersectionParameters

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private finite_physicalSites from PhysicalEventApproximation

structure SpectatorSphereData {K : AnalyticKnot} (E : CrossingWindow K) (j ρ : ℝ) where
  u : ℝ
  v : ℝ
  first : E.a<u ∧ u<j
  last : j<v ∧ v<E.L
  keepFirst : u∈E.D.retainedParams E.L
  keepLast : v∈E.D.retainedParams E.L
  source : ∀ z∈Icc E.a (E.a+1), K.curve z∈sphere (K.curve j) ρ ↔ z=u ∨ z=v
  rooms : ∀ k∈E.D.sites, ∃ d>0, E.D.room k ⊆ ball (K.curve k) d ∧
    Disjoint (ball (K.curve k) d) (sphere (K.curve j) ρ)
  returning : ∀ s∈Icc E.L E.R, ∃ p q : ℝ, 0<p ∧ p<q ∧ q<1 ∧
    ∀ w : ℝ, edge (K.curve E.a) (K.curve s) w∈sphere (K.curve j) ρ ↔ w=p ∨ w=q

theorem localized_spectator_spheres (K : AnalyticKnot) {a t : ℝ} (turn : t<a+1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∀ j∈E.D.sites, Nonempty (SpectatorSphereData E j ρ) := by
  classical
  let S := physicalSites K a t
  have fin : S.Finite := finite_physicalSites K a t
  have pair : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j∈S, ∀ k∈S, k≠j → 2*ρ<dist (K.curve j) (K.curve k) := by
    apply fin.eventually_all.mpr
    intro j hj
    apply fin.eventually_all.mpr
    intro k hk
    by_cases eq : k=j
    · exact Eventually.of_forall (fun _ h => (h eq).elim)
    have ne : K.curve j≠K.curve k := by
      rcases lt_or_gt_of_ne eq with lt|gt
      · exact curve_distinct_short K lt (by linarith [hj.1.2,hk.1.1])
      · exact (curve_distinct_short K gt (by linarith [hj.1.1,hk.1.2])).symm
    filter_upwards [(eventually_lt_nhds (half_pos (dist_pos.mpr ne))).filter_mono nhdsWithin_le_nhds] with ρ small
    exact fun _ => by linarith
  filter_upwards [pair,full_turn_spectator_sphere_parameters K turn,self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with ρ apart both positive
  have eventuallyAt (j) (hj : j∈S) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ u∈Ioo a j, ∃ v∈Ioo j (t-ε), (∀ z∈Icc a (a+1), K.curve z∈sphere (K.curve j) ρ ↔ z=u ∨ z=v) ∧
        ∀ s∈ball t ε, ∃ p q : ℝ, 0<p ∧ p<q ∧ q<1 ∧
          ∀ w : ℝ, edge (K.curve a) (K.curve s) w∈sphere (K.curve j) ρ ↔ w=p ∨ w=q := by
    obtain ⟨u,hu,v,hv,source,ret⟩ := both j hj
    obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp ret
    filter_upwards [(eventually_lt_nhds dp).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr hv.2)).filter_mono nhdsWithin_le_nhds] with ε tiny below
    exact ⟨u,hu,v,⟨hv.1,by linarith⟩,source,fun _ hs => near (ball_subset_ball tiny.le hs)⟩
  obtain ⟨ε,all,small,ep⟩ := ((fin.eventually_all.mpr eventuallyAt).and
    (((eventually_lt_nhds (show 0<ρ from positive)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a:=0) (s:=Ioi 0)))).exists
  refine ⟨ε,ep,?_⟩
  intro i E loc j hj
  have base : E.a=a := loc.anchor
  have js := (loc.sites j).mp hj
  obtain ⟨u,hu,v,hv,source,ret⟩ := all j js
  have ae : E.a<u := base ▸ hu.1
  have vL := hv.2.trans loc.bracket.1
  have ordered := hu.2.trans hv.1
  have inU : u∈Icc a (a+1) := ⟨hu.1.le,(hu.2.trans (js.1.2.trans turn)).le⟩
  have inV : v∈Icc a (a+1) := ⟨(hu.1.trans ordered).le,(hv.2.trans ((sub_lt_self _ ep).trans turn)).le⟩
  have endsAway (k) (hk : k∈E.D.sites) : Disjoint (ball (K.curve k) ε) (sphere (K.curve j) ρ) := by
    apply Set.disjoint_left.mpr
    intro x room on
    have dx : dist x (K.curve k)<ε := room
    have dj := mem_sphere.mp on
    by_cases eq : k=j
    · subst k; linarith
    have sep := apart j js k ((loc.sites k).mp hk) eq
    linarith [dist_triangle_left (K.curve j) (K.curve k) x]
  have kept (z) (az : E.a≤z) (zL : z≤E.L) (on : K.curve z∈sphere (K.curve j) ρ) : z∈E.D.retainedParams E.L := by
    refine ⟨⟨az,zL⟩,?_⟩
    intro k hk inc
    exact Set.disjoint_left.mp (endsAway k hk) (loc.support k (E.D.localArc k hk ⟨z,Ioo_subset_Icc_self inc,rfl⟩)) on
  refine ⟨⟨u,v,⟨ae,hu.2⟩,⟨hv.1,vL⟩,kept _ ae.le (ordered.trans vL).le ((source _ inU).mpr (.inl rfl)),
    kept _ (ae.trans ordered).le vL.le ((source _ inV).mpr (.inr rfl)),base ▸ source,fun k hk => ⟨ε,ep,loc.support k,endsAway k hk⟩,?_⟩⟩
  intro s hs
  rw [base]
  exact ret s (show s∈ball t ε by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2,loc.bracket.1,loc.bracket.2.2.2])

theorem SpectatorSphereData.disjoint_strands {K : AnalyticKnot} {E : CrossingWindow K} {j ρ : ℝ}
    (G : SpectatorSphereData E j ρ) {s : ℝ} (hs : s∈Icc E.L E.R) :
    Disjoint ({K.curve G.u,K.curve G.v} : Set Space) (edge (K.curve E.a) (K.curve s) '' Ioo 0 1) := by
  apply Set.disjoint_left.mpr
  rintro _ (rfl|mem) ⟨w,hw,eq⟩
  · obtain ⟨k,hk,cross⟩ := E.D.retained s hs G.u ⟨G.first.1,((G.first.2.trans G.last.1).trans G.last.2).trans_le hs.1⟩ w hw eq.symm
    exact G.keepFirst.2 k hk cross
  · obtain rfl : _=K.curve G.v := mem
    obtain ⟨k,hk,cross⟩ := E.D.retained s hs G.v ⟨(G.first.1.trans G.first.2).trans G.last.1,G.last.2.trans_le hs.1⟩ w hw eq.symm
    exact G.keepLast.2 k hk cross

end
end Trefoil.OneHole.Extraction
