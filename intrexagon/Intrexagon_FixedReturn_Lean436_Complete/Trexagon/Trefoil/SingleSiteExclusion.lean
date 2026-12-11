import TrexagonCompat
import Trefoil.GoodPlaneTerminalCap
import Trefoil.SelectedIsolatedObstruction
import Trefoil.IsolatedSourceCut

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private terminal_room from Trefoil.IsolatedSourceCut
open private corner_in_return_or_ball from Trefoil.CappedSmoothing

theorem single_site_excludes_loss (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬HasTrefoilHexagon K) {a t i : ℝ} (span : t<a+1)
    (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (ruling : ContactRuling K a t) (good : GoodPlaneAnchor K a) : ExcludesLoss K a t i := by
  obtain ⟨R₀,Rp,d,dp,room⟩ := terminal_room K site span
  have sp : 0<dist (K.curve i) (K.curve t) := dist_pos.mpr
    (curve_distinct_short K site.1.2 (by linarith [site.1.1])).symm
  let R := min R₀ (dist (K.curve i) (K.curve t)/2)
  have rp : 0<R := lt_min Rp (by positivity)
  obtain ⟨L,U,Lt,tU,order⟩ := EndpointBall.uniform_radial_order K t
  obtain ⟨δ,δp,near⟩ := Metric.mem_nhds_iff.mp ((K.analytic.contDiff (n:=1)).continuous.continuousAt
    (x:=t) (ball_mem_nhds (K.curve t) (show 0<R/4 by linarith)))
  let η := min δ (min (t-L) (U-t))
  have ep : 0<η := lt_min δp (lt_min (sub_pos.mpr Lt) (sub_pos.mpr tU))
  obtain ⟨f,hf,e,ePos,cap⟩ := terminal_cap_clear_with_frame K span site ep
  have if' := (le_max_left i (t-η)).trans_lt hf.1
  have tf := (le_max_right i (t-η)).trans_lt hf.1
  obtain ⟨k,kp,sectors⟩ := sectors_clear_before_terminal_trim K span site single ruling.anchor
    (.inr (ruling.fans i ⟨site.1.1,site.1.2.trans span⟩)) if' hf.2
  let ε := min (min d e) (min k (min η (R/4)))
  have pos : 0<ε := lt_min (lt_min dp ePos) (lt_min kp (lt_min ep (by linarith)))
  have ed : ε≤d := (min_le_left ..).trans (min_le_left ..)
  have ee : ε≤e := (min_le_left ..).trans (min_le_right ..)
  have ek : ε≤k := (min_le_right ..).trans (min_le_left ..)
  have eη : ε≤η := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have eR : ε≤R/4 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨ε,pos,?_⟩
  intro old original
  obtain ⟨E,loc,_,_,G,ga,gl,gr,gb⟩ := localized_loss_on_good_plane K knotted original pos site single good ruling
  let l := (E.D.cut i).1
  let r := (E.D.cut i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve l
  let Q := K.curve r
  have bd : dist E.b t<ε := by
    rw [Real.dist_eq,abs_lt]; obtain ⟨_,lp,pb,bq,qr,_⟩ := E.times
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2]
  have bt := (abs_lt.mp (show |E.b-t|<η from bd.trans_le eη))
  have hL : η≤t-L := (min_le_right ..).trans (min_le_left ..)
  have hU : η≤U-t := (min_le_right ..).trans (min_le_right ..)
  have fL : L≤f := by linarith
  have bRange : E.b∈Icc L U := ⟨by linarith [bt.1],by linarith [bt.2]⟩
  have bNear : dist B (K.curve t)<R/4 := near (bd.trans_le (eη.trans (min_le_left ..)))
  have fNear : dist (K.curve f) (K.curve t)<R/4 := near (show f∈ball t δ by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hf.2)]
    linarith [show η≤δ from min_le_left ..])
  obtain ⟨rf,fb,_,radial,_,_,capClear⟩ := cap E.toCrossingWindow (loc.mono ee)
  obtain ⟨v,hv,w,hw,hit,rest⟩ := sectors E.toCrossingWindow (loc.mono ek)
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  have lr := li.trans ir
  have rb := rf.trans fb
  obtain ⟨_,_,_,bq,qR,Ra⟩ := E.times
  have short := bq.trans (qR.trans Ra)
  have anti := (order E.b bRange).2.mono (Icc_subset_Icc_left fL)
  obtain ⟨J,far,jret,jright,jcap⟩ := good_plane_terminal_cap G (al.trans lr) rf fb short ga gr gb anti
  have remote (x : Space) (hx : R≤dist x (K.curve t)) : J x=x := far x (by
    change dist (K.curve f) B≤dist x B
    linarith [dist_triangle_right (K.curve f) B (K.curve t),dist_triangle x B (K.curve t)])
  have early {x : Space} (hx : x∈closedArc K E.a l) : J x=x :=
    remote x ((min_le_left ..).trans (room E.toCrossingWindow (loc.mono ed) x hx).le)
  have siteFix {x : Space} (hx : x∈ball (K.curve i) ε) : J x=x := by
    apply remote
    have h := dist_triangle_left (K.curve i) (K.curve t) x
    linarith [show R≤dist (K.curve i) (K.curve t)/2 from min_le_right ..,mem_ball.mp hx]
  have only (j : ℝ) (hj : j∈E.D.sites) := single j ((loc.sites j).mp hj)
  have raw : PrivateCut K E.a l r E.b G :=
    ⟨⟨al,lr,rb,short⟩,⟨ga,gl,gr,gb⟩,⟨v,hv,w,hw,hit⟩,E.D.transverse i loc.active.1 E.b loc.active.2,
      simple_of_good_hits G al (by linarith) ga gl,simple_of_good_hits G rb (by linarith) gr gb,
      private_loops_disjoint G al lr rb short ga gl gr gb hv hw hit (E.D.transverse i loc.active.1 E.b loc.active.2)⟩
  have sides : EqOn J id (segment ℝ A P∪segment ℝ B Q) := by
    intro x hx; rcases hx with h|h
    · exact early (.inr (((segment_symm ℝ A P).trans (segment_eq_image ℝ P A)).le h))
    · exact jright h
  have img : J '' (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)=
      (K.curve '' Icc E.a l ∪ K.curve '' Icc r f) ∪ edge (K.curve f) B '' Icc 0 1 := by
    have aFix : EqOn J id (K.curve '' Icc E.a l) := fun x hx => early (.inl hx)
    have rFix : EqOn J id (K.curve '' Icc r f) := by
      rintro _ ⟨s,hs,rfl⟩; exact far _ (radial s hs)
    have imgCap : J '' (K.curve '' Icc f E.b)=edge (K.curve f) B '' Icc 0 1 := jcap
    rw [←Icc_union_Icc_eq_Icc (a:=r) (b:=f) (c:=E.b) rf.le fb.le,image_union,image_union,image_union,
      imgCap,aFix.image_eq_self,rFix.image_eq_self,union_assoc]
  have allFans : ∀ s∈Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a s) := by
    rw [show E.a=a from loc.anchor]; exact ruling.fans
  obtain ⟨fan⟩ := allFans _ ⟨al.trans (lr.trans rb),short⟩
  apply Event.no_crossing_isotopy E
  apply crossing_after_source_straightening (E:=E.toCrossingWindow) fan noHex only raw J jret sides
  · intro C
    have inRoom := E.D.localEdge C.i C.site
    have frac := C.central_attachment_fractions.1
    have positive (q) (hq : q∈({C.v,C.w,1-C.v,1-C.w} : Set ℝ)) : 0<q :=
      (div_pos_iff_of_pos_left C.positive).mp (frac q hq).1
    have cv : C.v∈Icc (0:ℝ) 1 := ⟨(positive _ (by simp)).le,by linarith [positive (1-C.v) (by simp)]⟩
    have center := loc.support C.i (inRoom ⟨C.v,cv,rfl⟩)
    rw [only C.i C.site] at center ⊢
    filter_upwards [isOpen_ball.mem_nhds center] with x hx; exact siteFix hx
  · intro C side
    dsimp only
    intro x hx
    have ci := only C.i C.site
    have near := corner_in_return_or_ball C (ci.symm ▸ loc) side hx
    rcases near with h|h
    · exact jret h
    · exact siteFix (ci ▸ h)
  · intro v' hv' w' hw'
    dsimp only
    intro hit' h hh
    obtain ⟨Y,unique,_⟩ := E.crossing
    have same {z u : ℝ} (hz : z∈Ioo (0:ℝ) 1) (hu : u∈Ioo (0:ℝ) 1) (eqn : edge P Q z=edge A B u) :
        edge P Q z=Y := by
      apply mem_singleton_iff.mp
      rw [←unique]
      exact ⟨mem_iUnion₂.mpr ⟨i,loc.active.1,z,Ioo_subset_Icc_self hz,rfl⟩,u,Ioo_subset_Icc_self hu,eqn.symm⟩
    have eq := (same hv' hw' hit').trans (same hv hw hit).symm
    change Disjoint (movingStrip (edge P Q v') A P h h ∪ movingStrip (edge P Q v') B Q h h) _
    rw [eq,img]
    exact (disjoint_union_right.mpr ⟨rest h h hh.2,capClear v (Ioo_subset_Icc_self hv) h h hh.2⟩).mono_left
      (union_subset_union subset_union_left subset_union_left)

theorem classified_multiple_loss_of_counterexample (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K) :
    ∃ a t i : ℝ, a∈Ico (0:ℝ) 1 ∧ Exposed K a ∧ GoodPlaneAnchor K a ∧ contact K a t ∧
      i∈physicalSites K a t ∧ LossAtAllScales K a t i ∧ Nonempty (ContactCase K a t i) ∧
      ∃ j∈physicalSites K a t, j≠i := by
  classical
  obtain ⟨a,t,i,ha,out,ex,ct,hi,all,cases⟩ := classified_loss_with_anchor_choice K knotted _
    (good_plane_anchor_choice K (nonplanar_of_knotted K knotted))
  have good : GoodPlaneAnchor K a := by
    by_contra bad; exact out ⟨Ico_subset_Icc_self ha,bad⟩
  refine ⟨a,t,i,ha,ex,good,ct,hi,all,cases,?_⟩
  obtain ⟨C⟩ := cases
  cases C with
  | single ruling only =>
    obtain ⟨F,hF⟩ := all 1 one_pos
    have span : t<a+1 := by rw [←hF.anchor]; exact hF.bracket.2.2.1.trans F.times.2.2.2.2.2
    exact False.elim ((excludesLoss_iff_not_all_scales.mp (single_site_excludes_loss K knotted noHex span hi only ruling good)) all)
  | nondevelopable _ multiple _ _ => exact multiple
  | developableWithoutMovingFocus _ multiple _ _ => exact multiple
  | developableWithMovingFocus _ multiple _ _ => exact multiple

end
end Trefoil.OneHole.Extraction
