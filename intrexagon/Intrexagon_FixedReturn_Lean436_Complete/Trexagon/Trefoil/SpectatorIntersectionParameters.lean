import TrexagonCompat
import Trefoil.SpectatorSphereCuts

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology RealInnerProductSpace
noncomputable section
open private finite_physicalSites from PhysicalEventApproximation

private theorem source_sphere_pair (K : AnalyticKnot) {a j t : ℝ}
    (aj : a<j) (jt : j<t) (turn : t<a+1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ u∈Ioo a j, ∃ v∈Ioo j t,
      ∀ z∈Icc a (a+1), K.curve z∈sphere (K.curve j) ρ ↔ z=u ∨ z=v := by
  have cf := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨L,R,lj,jr,order⟩ := EndpointBall.uniform_radial_order K j
  let l := (max a L+j)/2
  let h := (min t R+j)/2
  have jl : l<j := by dsimp [l]; linarith [max_lt aj lj]
  have al : a<l := by dsimp [l]; linarith [le_max_left a L]
  have Ll : L≤l := by dsimp [l]; linarith [le_max_right a L]
  have jh : j<h := by dsimp [h]; linarith [lt_min jt jr]
  have ht : h<t := by dsimp [h]; linarith [min_le_left t R]
  have hR : h≤R := by dsimp [h]; linarith [min_le_right t R]
  let T := K.curve '' (Icc a (a+1) \ Ioo l h)
  have comp : IsCompact T := (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image cf
  have miss : K.curve j∉T := by
    rintro ⟨z,hz,eq⟩
    rcases lt_trichotomy z j with less|same|more
    · exact (curve_distinct_short K less (by linarith [hz.1.1])).symm eq
    · exact hz.2 (same ▸ ⟨jl,jh⟩)
    · exact curve_distinct_short K more (by linarith [hz.1.2]) eq
  obtain ⟨d,dp,far⟩ := Metric.mem_nhds_iff.mp (comp.isClosed.isOpen_compl.mem_nhds miss)
  have away {z} (hz : z∈Icc a (a+1)) (out : z∉Ioo l h) : d≤dist (K.curve z) (K.curve j) :=
    le_of_not_gt (fun near => far (show K.curve z∈ball (K.curve j) d from near) ⟨z,⟨hz,out⟩,rfl⟩)
  filter_upwards [(eventually_lt_nhds dp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with ρ small positive
  have low := away (z:=l) ⟨al.le,(jl.trans (jt.trans turn)).le⟩ (fun x => lt_irrefl _ x.1)
  have high := away (z:=h) ⟨(aj.trans jh).le,(ht.trans turn).le⟩ (fun x => lt_irrefl _ x.2)
  obtain ⟨u,hu,v,hv,su,sv⟩ := MarkedCrossingChart.two_sphere_cuts K.curve cf (K.curve j) jl jh
    (small.trans_le low) (by simpa using! positive) (small.trans_le high)
  obtain ⟨inc,dec⟩ := order j ⟨lj.le,jr.le⟩
  refine ⟨u,⟨al.trans hu.1,hu.2⟩,v,⟨hv.1,hv.2.trans ht⟩,?_⟩
  intro z hz
  constructor
  · intro hit
    have distEq := mem_sphere.mp hit
    have sh : z∈Ioo l h := Classical.byContradiction (fun out => not_lt_of_ge (away hz out) (distEq ▸ small))
    rcases le_total z j with left|right
    · left
      apply dec.injOn ⟨Ll.trans sh.1.le,left⟩ ⟨Ll.trans hu.1.le,hu.2.le⟩
      simpa only [←dist_eq_norm] using! distEq.trans (mem_sphere.mp su).symm
    · right
      apply inc.injOn ⟨right,sh.2.le.trans hR⟩ ⟨hv.1.le,hv.2.le.trans hR⟩
      simpa only [←dist_eq_norm] using! distEq.trans (mem_sphere.mp sv).symm
  · rintro (rfl|rfl) <;> assumption

private theorem chord_only_two {A B O : Space} {ρ p q : ℝ} (ab : A≠B) (pq : p≠q)
    (hp : edge A B p∈sphere O ρ) (hq : edge A B q∈sphere O ρ) (w : ℝ) :
    edge A B w∈sphere O ρ ↔ w=p ∨ w=q := by
  let V := B-A
  let U := A-O
  have vn : ⟪V,V⟫≠0 := (real_inner_self_pos.mpr (sub_ne_zero.mpr ab.symm)).ne'
  have polynomial {s} (on : edge A B s∈sphere O ρ) :
      ⟪U,U⟫+s*(⟪U,V⟫+⟪V,U⟫)+s^2*⟪V,V⟫=ρ^2 := by
    have e : ‖edge A B s-O‖=ρ := mem_sphere.mp on
    rw [←e,←real_inner_self_eq_norm_sq,show edge A B s-O=U+s • V by dsimp [U,V,edge]; module]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  constructor
  · intro hit
    have fact (x y : ℝ) (hx : edge A B x∈sphere O ρ) (hy : edge A B y∈sphere O ρ) :
        (x-y)*((x+y)*⟪V,V⟫+(⟪U,V⟫+⟪V,U⟫))=0 := by linear_combination polynomial hx-polynomial hy
    have one := (mul_eq_zero.mp (fact p q hp hq)).resolve_left (sub_ne_zero.mpr pq)
    rcases mul_eq_zero.mp (fact w p hit hp) with zero|other
    · exact .inl (sub_eq_zero.mp zero)
    · right
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (w-q)*⟪V,V⟫=0)).resolve_right vn
      linear_combination other-one
  · rintro (rfl|rfl) <;> assumption

theorem full_turn_spectator_sphere_parameters (K : AnalyticKnot) {a t : ℝ} (turn : t<a+1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j∈physicalSites K a t,
      ∃ u∈Ioo a j, ∃ v∈Ioo j t,
        (∀ z∈Icc a (a+1), K.curve z∈sphere (K.curve j) ρ ↔ z=u ∨ z=v) ∧
        ∀ᶠ s in 𝓝 t, ∃ p q : ℝ, 0<p ∧ p<q ∧ q<1 ∧
          ∀ w : ℝ, edge (K.curve a) (K.curve s) w∈sphere (K.curve j) ρ ↔ w=p ∨ w=q := by
  apply (finite_physicalSites K a t).eventually_all.mpr
  intro j hj
  obtain ⟨z,hz,hit⟩ := hj.2
  have aj := hj.1.1
  have jt := hj.1.2
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have da := dist_pos.mpr (curve_distinct_short K aj (jt.trans turn)).symm
  have db := dist_pos.mpr (curve_distinct_short K jt (by linarith))
  filter_upwards [source_sphere_pair K aj jt turn,
    (eventually_lt_nhds da).filter_mono nhdsWithin_le_nhds,(eventually_lt_nhds db).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with ρ src first last rp
  obtain ⟨u,hu,v,hv,exactSource⟩ := src
  refine ⟨u,hu,v,hv,exactSource,?_⟩
  have center : Continuous (fun s => dist (edge (K.curve a) (K.curve s) z) (K.curve j)) := by unfold edge; fun_prop
  have inside : dist (edge (K.curve a) (K.curve t) z) (K.curve j)<ρ := by simpa [←hit] using! rp
  have far : ∀ᶠ s in 𝓝 t, ρ<dist (K.curve s) (K.curve j) := (cf.dist continuous_const).continuousAt.eventually_const_lt last
  filter_upwards [far,center.continuousAt.eventually_lt_const inside,eventually_gt_nhds (aj.trans jt),
    eventually_lt_nhds turn] with s away middle as' short
  obtain ⟨p,hp,q,hq,P,Q⟩ := MarkedCrossingChart.two_sphere_cuts (edge (K.curve a) (K.curve s))
    (by unfold edge; fun_prop) (K.curve j) hz.1 hz.2 (by simpa [edge] using! first) middle (by simpa [edge] using! away)
  exact ⟨p,q,hp.1,hp.2.trans hq.1,hq.2,chord_only_two (curve_distinct_short K as' short).symm (hp.2.trans hq.1).ne P Q⟩

end
end Trefoil.OneHole.Extraction
