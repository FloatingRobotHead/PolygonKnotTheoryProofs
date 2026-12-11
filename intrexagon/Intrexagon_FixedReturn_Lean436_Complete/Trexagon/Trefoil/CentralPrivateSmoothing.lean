import TrexagonCompat
import Trefoil.TerminalCornerMotion
import Trefoil.PrivateCutMotion
import Trefoil.SingleSitePhysicalSplit

namespace Trefoil.Tangle.MarkedCrossingChart
open Set OneHole OneHole.Extraction

noncomputable def privateAttachment {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E)
    (p : Marks) (e : Bool) (u : Time) : Space :=
  let a := C.radius / (if e then 1-C.w else C.w)
  let b := C.radius / (if e then 1-C.v else C.v)
  edge (K.curve (if e then p.2.2 else p.1.1)) (K.curve (if e then p.2.1 else p.1.2))
    ((1+(-(u:ℝ)*a+(1-u.val)*b))/2)

end Trefoil.Tangle.MarkedCrossingChart

namespace Trefoil.OneHole.Extraction
open Set Tangle Filter Metric
open scoped Topology
open private reverse_open_edge from Trefoil.SingleSiteCornerSplit
open private corner_one edge_reversed fixed_image from SplitnessTransfer

private theorem attachment_abscissa {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (u : Time) : -(u:ℝ)*a+(1-u.val)*b ∈ Icc (-1:ℝ) 1 := by
  have m := convex_Icc (-1:ℝ) 1 (show -a ∈ Icc (-1:ℝ) 1 from ⟨by linarith [ha.2],by linarith [ha.1]⟩)
    (show b ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hb.1],hb.2.le⟩) u.property.1 (sub_nonneg.mpr u.property.2)
    (by ring : u.val + (1-u.val) = 1)
  simpa only [smul_eq_mul,mul_neg,neg_mul] using! m

private theorem lower_side {X A B : Space} {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (H : Space ≃ₜ Space) (move : ∀ x ∈ Icc (-1:ℝ) 1,
      H (cornerArc X A B 1 x) = cornerArc X A B (bridgeHeight a b x) x) :
    H '' (edge A B '' Icc 0 1) = cornerWithFeet X A B a b ∧ ∀ u : Time,
      H (edge A B ((1+(-(u:ℝ)*a+(1-u.val)*b))/2))=edge (edge X B b) (edge X A a) u.val := by
  constructor
  · rw [←corner_one X A B,←bridgeHeight_trace X A B ha hb,image_image]
    exact image_congr move
  · intro u
    let x := -(u:ℝ)*a+(1-u.val)*b
    have hx := attachment_abscissa ha hb u
    rw [←corner_straight X A B hx,move _ hx]
    have eq := bridgeHeight_point X A B ha.1 hb.1 (1-u.val) ⟨sub_nonneg.mpr u.property.2,by linarith [u.property.1]⟩
    simp only [sub_sub_cancel] at eq
    exact eq.trans (EndpointBall.revEdge _ _ _)

theorem single_site_private_smoothing (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t i : ℝ} (span : t<a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : SiteObservation K a t i)
    (moving : EndpointHeight K a t) :
    ∃ ε > 0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ C : MarkedCrossingChart E, C.i=i ∧
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)), ∃ G : GoodCut K,
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K p.1.1 p.1.2 = range (C.smoothingCircle E.b false) ∧
          H 1 '' closedArc K p.2.1 p.2.2 = range (C.smoothingCircle E.b true) ∧
          ∀ e u, H 1 (C.privateAttachment p e u)=C.endCap E.b (MarkedCrossingChart.face e) u := by
  obtain ⟨ε,pos,restore⟩ := single_site_straightening K span site single exposed active moving
  refine ⟨ε,pos,?_⟩
  intro E loc fan
  obtain ⟨C,ci,tr⟩ := MarkedCrossingChart.single_site_chart_circles loc single fan
  subst i
  obtain ⟨v,hv,w,hw,hit,clear,_⟩ := restore E loc
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve l
  let Q := K.curve r
  let X := edge P Q v
  let S := K.curve '' Icc E.a l
  let T := K.curve '' Icc r E.b
  have cont := (K.analytic.contDiff (n:=1)).continuous
  have closed : IsClosed (S ∪ T) := (isCompact_Icc.image cont).isClosed.union (isCompact_Icc.image cont).isClosed
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  obtain ⟨_,Lp,pb,bq,qR,Ra⟩ := E.times
  have lr := li.trans ir
  have rb := rL.trans (Lp.trans pb)
  have turn := (bq.trans qR).trans Ra
  have ind := E.D.transverse C.i C.site E.b loc.active.2
  have center : edge P Q C.v=X := C.center_eq_of_hit hv hw hit
  obtain ⟨frac,pf,af,qf,bf⟩ := C.central_attachment_fractions
  rw [center] at pf af qf bf
  let a₀ := C.radius/C.w
  let b₀ := C.radius/C.v
  let a₁ := C.radius/(1-C.w)
  let b₁ := C.radius/(1-C.v)
  have ha : a₀ ∈ Ioo (0:ℝ) 1 := frac _ (by simp)
  have hb : b₀ ∈ Ioo (0:ℝ) 1 := frac _ (by simp)
  have hc : a₁ ∈ Ioo (0:ℝ) 1 := frac _ (by simp)
  have hd : b₁ ∈ Ioo (0:ℝ) 1 := frac _ (by simp)
  have prof {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (x : ℝ) :
      bridgeHeight u v x ∈ Ioc (0:ℝ) 1 :=
    let h := bridgeHeight_mem (show u ∈ Icc (min u v) 1 from ⟨min_le_left ..,hu.2.le⟩)
      (show v ∈ Icc (min u v) 1 from ⟨min_le_right ..,hv.2.le⟩) x
    ⟨(lt_min hu.1 hv.1).trans_le h.1,h.2⟩
  obtain ⟨F,cf,ci,fz,fix,m₀,m₁⟩ := labelled_terminal_bridge_motion X A B P Q _ hv hw rfl hit ind
    (bridgeHeight a₀ b₀) (bridgeHeight a₁ b₁) (continuous_bridgeHeight ..) (continuous_bridgeHeight ..)
    (prof ha hb) (prof hc hd) closed clear
  obtain ⟨im₀,cap₀⟩ := lower_side ha hb (F 1) m₀
  obtain ⟨im₁,cap₁⟩ := lower_side hc hd (F 1) m₁
  obtain ⟨early,late⟩ := C.sourceWithConnector_eq_corners
  rw [center] at early late
  have leftImage : F 1 '' closedArc K E.a l=range (C.smoothingCircle E.b false) := by
    change F 1 '' (S ∪ edge P A '' Icc 0 1)=_
    rw [image_union,fixed_image _ _ (fun x hx => fix 1 x (Or.inl hx)),edge_reversed P A,
      im₀,(tr false).1,early]
  have rightImage : F 1 '' closedArc K r E.b=range (C.smoothingCircle E.b true) := by
    change F 1 '' (T ∪ edge B Q '' Icc 0 1)=_
    rw [image_union,fixed_image _ _ (fun x hx => fix 1 x (Or.inr hx)),im₁,(tr true).1,late]
  have safe := clear 0 0 zero_lt_one
  have sc : simpleClosure K E.a l := by
    apply safe.mono _ subset_union_left
    exact (reverse_open_edge A P).trans (subset_union_right.trans subset_union_left)
  have tc : simpleClosure K r E.b := safe.mono (subset_union_right.trans subset_union_right) subset_union_right
  have apart : Disjoint (closedArc K E.a l) (closedArc K r E.b) := by
    have dis := C.smoothingCircles_trace.self_of_nhds.2
    apply Set.disjoint_left.mpr
    intro y hy hz
    exact Set.disjoint_left.mp dis (leftImage ▸ mem_image_of_mem (F 1) hy) (rightImage ▸ mem_image_of_mem (F 1) hz)
  let np := nonplanar_of_knotted K knotted
  have cuts := private_cuts_accumulate np al lr rb turn hv hw hit ind
  refine ⟨C,rfl,(cuts.and_eventually (nearby_labelled_private_loop_motion_marked np al lr rb turn sc tc apart)).mono ?_⟩
  rintro p ⟨⟨G,cut⟩,near⟩
  obtain ⟨J,cj,ij,jz,j₀,j₁,d₀,d₁⟩ := near cut.firstSimple cut.secondSimple
  let H (u : Time) := (J u).symm.trans (F u)
  refine ⟨G,cut,H,cf.comp (continuous_fst.prodMk ij),cj.comp (continuous_fst.prodMk ci),?_,?_,?_,?_⟩
  · intro x
    change F 0 ((J 0).symm x)=x
    rw [fz]; exact (J 0).symm_apply_eq.mpr (jz x).symm
  · rw [←j₀,image_image]
    simpa [H] using! leftImage
  · rw [←j₁,image_image]
    simpa [H] using! rightImage
  · intro e u
    have unit {m n : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) (hn : n ∈ Ioo (0:ℝ) 1) :
        (1+(-(u:ℝ)*m+(1-u.val)*n))/2 ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [(attachment_abscissa hm hn u).1],by linarith [(attachment_abscissa hm hn u).2]⟩
    cases e
    · let k := (1+(-(u:ℝ)*a₀+(1-u.val)*b₀))/2
      change F 1 ((J 1).symm (edge (K.curve p.1.1) (K.curve p.1.2) k))=_
      rw [←d₀ k (unit ha hb),(J 1).symm_apply_apply,(tr false).2,af,pf]
      exact cap₀ u
    · let k := (1+(-(u:ℝ)*a₁+(1-u.val)*b₁))/2
      have hk : k ∈ Icc (0:ℝ) 1 := unit hc hd
      have middle := d₁ (1-k) ⟨by linarith [hk.2],by linarith [hk.1]⟩
      simp only [EndpointBall.revEdge] at middle
      change F 1 ((J 1).symm (edge (K.curve p.2.2) (K.curve p.2.1) k))=_
      rw [←middle,(J 1).symm_apply_apply,(tr true).2,bf,qf]
      exact cap₁ u

theorem single_central_private_smoothing_of_height (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t i : ℝ} (span : t<a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : EndpointHeight K a t) :
    ∃ ε > 0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ C : MarkedCrossingChart E, C.i=i ∧
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)), ∃ G : GoodCut K,
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K p.1.1 p.1.2 = range (C.smoothingCircle E.b false) ∧
          H 1 '' closedArc K p.2.1 p.2.2 = range (C.smoothingCircle E.b true) ∧
          ∀ e u, H 1 (C.privateAttachment p e u)=C.endCap E.b (MarkedCrossingChart.face e) u :=
  single_site_private_smoothing K knotted span site single exposed (.inl active) moving

theorem single_transverse_central_private_smoothing (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t i : ℝ} (span : t<a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ C : MarkedCrossingChart E, C.i=i ∧
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)), ∃ G : GoodCut K,
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K p.1.1 p.1.2 = range (C.smoothingCircle E.b false) ∧
          H 1 '' closedArc K p.2.1 p.2.2 = range (C.smoothingCircle E.b true) ∧
          ∀ e u, H 1 (C.privateAttachment p e u)=C.endCap E.b (MarkedCrossingChart.face e) u :=
  single_central_private_smoothing_of_height K knotted span site single exposed active (endpointHeight_of_transverse moving)

theorem single_site_split_nearby (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : SiteObservation K a t i)
    (moving : EndpointHeight K a t) :
    ∃ ε > 0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E) (D : Space ≃ₜ Space) (ρ : ℝ), C.i = i ∧ 0 < ρ ∧
        ∀ᶠ s in 𝓝 E.b, MapsTo D (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
          MapsTo D (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
          (s ≠ E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
            range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) := by
  obtain ⟨ε,ep,cuts⟩ := single_site_private_smoothing K knotted span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc fan
  obtain ⟨C,ci,near⟩ := cuts E loc fan
  obtain ⟨p,G,cut,H,_,_,_,left,right,_⟩ := near.exists
  obtain ⟨W,ρ,rp,inside,outside⟩ := private_loops_split_of_no_trexagon cut noHex
  let D := (H 1).symm.trans W
  have center := C.smoothingCircles_trace.self_of_nhds.1
  rw [(center false).2] at left
  rw [(center true).2] at right
  have first : MapsTo D (C.componentTrace E.b false) (ball 0 ρ) := by
    rw [← left]
    rintro _ ⟨x,hx,rfl⟩
    simpa [D] using! inside hx
  have second : MapsTo D (C.componentTrace E.b true) (closedBall 0 ρ)ᶜ := by
    rw [← right]
    rintro _ ⟨x,hx,rfl⟩
    simpa [D] using! outside hx
  refine ⟨C,D,ρ,ci,rp,?_⟩
  filter_upwards [C.fixed_sphere_near_event D ρ first second,C.smoothingCircles_trace] with s safe tr
  rw [(tr.1 false).2,(tr.1 true).2]
  exact safe

theorem single_surgeries_split_of_endpoint_height (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    {a t i : ℝ} (span : t<a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : EndpointHeight K a t) :
    ∃ ε > 0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E) (D : Space ≃ₜ Space) (ρ : ℝ), C.i = i ∧ 0 < ρ ∧
        ∀ᶠ s in 𝓝 E.b, MapsTo D (range (C.smoothingCircle s false)) (ball 0 ρ) ∧
          MapsTo D (range (C.smoothingCircle s true)) (closedBall 0 ρ)ᶜ ∧
          (s ≠ E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
            range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)) :=
  single_site_split_nearby K knotted noHex span site single exposed (.inl active) moving

end Trefoil.OneHole.Extraction
