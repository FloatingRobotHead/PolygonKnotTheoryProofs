import TrexagonCompat
import Trefoil.PrivateCapTransport

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private compact_closed_arc from LoopPersistence
open private attachment_abscissa from Trefoil.CentralPrivateSmoothing

private theorem terminal_room (K : AnalyticKnot) {a t i : ℝ} (site : i∈physicalSites K a t) (span : t<a+1) :
    ∃ R>0, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∀ x∈closedArc K E.a (E.D.cut i).1, R<dist x (K.curve t) := by
  obtain ⟨z,hz,hi⟩ := site.2
  have at' := site.1.1.trans site.1.2
  have ne := (curve_distinct_short K at' span).symm
  have inj : Function.Injective (edge (K.curve a) (K.curve t)) :=
    fun x y h => AffineMap.lineMap_injective ℝ ne (by simpa only [AffineMap.lineMap_apply_module,edge] using! h)
  have miss : K.curve t∉closedArc K a i := by
    rintro (⟨u,hu,eq⟩|⟨u,hu,eq⟩)
    · exact (curve_distinct_short K (hu.2.trans_lt site.1.2) (by linarith [hu.1])).symm eq
    · have m := inj (show edge (K.curve a) (K.curve t) ((1-u)*z)=edge (K.curve a) (K.curve t) 1 by
        calc
          _=edge (K.curve i) (K.curve a) u := by rw [hi]; unfold edge; module
          _=_ := by simpa [edge] using! eq)
      nlinarith [mul_nonneg hu.1 hz.1.le,hz.2]
  obtain ⟨d,dp,off⟩ := Metric.mem_nhds_iff.mp ((compact_closed_arc K a i).isClosed.isOpen_compl.mem_nhds miss)
  refine ⟨d/2,half_pos dp,d/2,half_pos dp,?_⟩
  intro E loc x hx
  obtain ⟨al,li,ir,_⟩ := E.D.order i loc.active.1
  have close := loc.support i (E.D.localArc i loc.active.1 ⟨(E.D.cut i).1,left_mem_Icc.mpr (li.trans ir).le,rfl⟩)
  change dist (K.curve (E.D.cut i).1) (K.curve i)<d/2 at close
  obtain base : E.a=a := loc.anchor
  rw (occs := .pos [1]) [base] at hx
  have away {y : Space} (inLoop : y∈closedArc K a i) : d≤dist y (K.curve t) :=
    le_of_not_gt (fun bad => off (show y∈ball (K.curve t) d from bad) inLoop)
  rcases hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · exact (half_lt_self dp).trans_le (away (.inl ⟨u,⟨hu.1,hu.2.trans li.le⟩,rfl⟩))
  · let P := K.curve (E.D.cut i).1
    let A := K.curve a
    let Q := K.curve i
    have near : dist (edge Q A u) (edge P A u)<d/2 := by
      rw [dist_eq_norm,show edge Q A u-edge P A u=(1-u) • (Q-P) by unfold edge; module,
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2),←dist_eq_norm,dist_comm Q P]
      exact (mul_le_mul_of_nonneg_right (sub_le_self 1 hu.1) dist_nonneg).trans_lt (by simpa using! close)
    have old := away (.inr ⟨u,hu,rfl⟩)
    have tri := dist_triangle (edge Q A u) (edge P A u) (K.curve t)
    change d≤dist (edge Q A u) (K.curve t) at old
    change d/2<dist (edge P A u) (K.curve t)
    linarith

theorem isolated_source_cut_realizes_smoothing (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    {a t i : ℝ} (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i)
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a]) (obs : SiteObservation K a t i) :
    ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ C : MarkedCrossingChart E, C.i=i ∧
        ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)), ∃ G : GoodCut K,
          PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
          ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
            Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
            H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle E.b false) ∧
            H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle E.b true) ∧
            ∀ e u, H 1 (C.privateAttachment p e u)=C.endCap E.b (MarkedCrossingChart.face e) u := by
  obtain ⟨R,rp,d,dp,room⟩ := terminal_room K site span
  have cf := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨δ,δp,near⟩ := Metric.mem_nhds_iff.mp (cf.continuousAt (x:=t) (ball_mem_nhds (K.curve t)
    (show 0<R/4 by linarith)))
  let η := min δ (R/4)
  have hp : 0<η := lt_min δp (by linarith)
  obtain ⟨f,hf,e,ep,ready⟩ := isolated_capped_smoothing_with_private_data K span site single anchor obs hp
  let ε := min e (min d η)
  refine ⟨ε,lt_min ep (lt_min dp hp),?_⟩
  intro E loc fan
  obtain ⟨data,C,ci,F,cf',if',fz,im₀,im₁,material⟩ := ready E (loc.mono (min_le_left ..)) fan
  subst i
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  have eth : ε≤η := (min_le_right ..).trans (min_le_right ..)
  have fresh := room E (loc.mono ((min_le_right ..).trans (min_le_left ..)))
  have closeB : dist E.b t<ε := by
    rw [Real.dist_eq,abs_lt]
    obtain ⟨_,lp,pb,bq,qr,_⟩ := E.times
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2]
  have bNear : dist (K.curve E.b) (K.curve t)<R/4 := near (show E.b∈ball t δ from closeB.trans_le (eth.trans (min_le_left ..)))
  have fNear : dist (K.curve f) (K.curve t)<R/4 := near (show f∈ball t δ by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hf.2)]
    linarith [(le_max_right (↑C.i : ℝ) (t-η)).trans_lt hf.1,min_le_left δ (R/4)])
  have radius := dist_triangle_right (K.curve f) (K.curve E.b) (K.curve t)
  have off : Disjoint (closedArc K E.a l) (cappedClosure K r f E.b) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp C.smoothingCircles_trace.self_of_nhds.2 (im₀ ▸ mem_image_of_mem (F 1) hx)
      (im₁ ▸ mem_image_of_mem (F 1) hy)
  have pole : Disjoint (closedArc K E.a l) (closedBall (K.curve t) η) := Set.disjoint_left.mpr
    (fun x h inBall => not_lt_of_ge ((mem_closedBall.mp inBall).trans ((min_le_right ..).trans (by linarith : R/4≤R))) (fresh x h))
  have capBall : Disjoint (closedArc K E.a l) (closedBall (K.curve E.b) (dist (K.curve f) (K.curve E.b))) := by
    apply Set.disjoint_left.mpr
    intro x h small
    linarith [fresh x h,mem_closedBall.mp small,dist_triangle x (K.curve E.b) (K.curve t)]
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  obtain ⟨_,lp,pb,bq,qr,ra⟩ := E.times
  have turn := bq.trans (qr.trans ra)
  have rb := rL.trans (lp.trans pb)
  have np := nonplanar_of_knotted K knotted
  obtain ⟨_,v,hv,w,hw,hit⟩ := loc.active.2
  have choices := private_cuts_accumulate np al (li.trans ir) rb turn hv hw hit
    (E.D.transverse C.i C.site E.b loc.active.2)
  have motions := nearby_original_loops_of_prepared_cap np al (li.trans ir) turn data off pole capBall
  refine ⟨C,rfl,(choices.and_eventually motions).mono ?_⟩
  rintro p ⟨⟨G,cut⟩,motion⟩
  obtain ⟨J,cj,ij,jz,j₀,j₁,d₀,d₁⟩ := motion cut.firstSimple cut.secondSimple
  let H (u : Time) := (J u).symm.trans (F u)
  refine ⟨G,cut,H,cf'.comp (continuous_fst.prodMk ij),cj.comp (continuous_fst.prodMk if'),?_,?_,?_,?_⟩
  · intro x
    change F 0 ((J 0).symm x)=x
    rw [fz]; exact (J 0).symm_apply_eq.mpr (jz x).symm
  · rw [←j₀,image_image]; simpa [H] using! im₀
  · rw [←j₁,image_image]; simpa [H] using! im₁
  · intro e u
    let m := C.radius/(if e then 1-C.w else C.w)
    let n := C.radius/(if e then 1-C.v else C.v)
    let k := (1+(-(u:ℝ)*m+(1-u.val)*n))/2
    obtain ⟨fractions,_⟩ := C.central_attachment_fractions
    have hm : m∈Ioo (0:ℝ) 1 := by cases e <;> exact fractions _ (by simp)
    have hn : n∈Ioo (0:ℝ) 1 := by cases e <;> exact fractions _ (by simp)
    have hk : k∈Icc (0:ℝ) 1 := ⟨by dsimp [k]; linarith [(attachment_abscissa hm hn u).1],
      by dsimp [k]; linarith [(attachment_abscissa hm hn u).2]⟩
    have maps : J 1 (C.privateAttachment ((E.a,l),(r,E.b)) e u)=C.privateAttachment p e u := by
      cases e
      · exact d₀ k hk
      · have rev := d₁ (1-k) ⟨by linarith [hk.2],by linarith [hk.1]⟩
        simpa only [EndpointBall.revEdge] using! rev
    change F 1 ((J 1).symm _)=_
    rw [←maps,(J 1).symm_apply_apply]
    exact material e u

end
end Trefoil.OneHole.Extraction
