import TrexagonCompat
import Trefoil.SimultaneousGoodPlaneCuts
import Trefoil.FourMarkedSmoothing
import Trefoil.SingleSiteExclusion

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section
open private oriented_marks from Trefoil.AccessiblePhysicalSmoothing
open private third_point_off_secant from TransferGeometry
open private return_marks_on_arms from Trefoil.FourMarkedSmoothing

theorem accessible_smoothing_realized_by_exact_source_cut (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ExactPrivateCuts E.D → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E) (G : GoodCut K),
        let p : Marks := ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b))
        PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧ ∀ᶠ s in 𝓝 E.b, C.AccessibleSlice s ∅ →
          ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
            Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
            H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
            H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
            (∀ e (u : Time), H 1 (privateSidePoint K p e ((2-u.val)/4))=C.endCap s (face e) u) ∧
            ∀ j∈E.D.sites.erase C.i, FourSpectatorMarks C s j ρ p (H 1) := by
  filter_upwards [localized_spectator_spheres K turn] with ρ geometry
  obtain ⟨ε,ep,spheres⟩ := geometry
  refine ⟨ε,ep,?_⟩
  intro i E loc exactCuts fan
  obtain ⟨C,use⟩ := chart_smoothing_motion_on_accessible_slices fan
  obtain ⟨G,cuts⟩ := exactCuts C.i C.site
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let p : Marks := ((E.a,l),(r,E.b))
  let q (s : ℝ) : Marks := ((E.a,l),(r,s))
  have cq : Continuous q := by dsimp [q]; fun_prop
  have bs : E.b∈Ioo E.L E.R := ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  have frac := C.central_attachment_fractions.1
  have pos (x : ℝ) (hx : x∈({C.v,C.w,1-C.v,1-C.w} : Set ℝ)) : 0<x :=
    (div_pos_iff_of_pos_left C.positive).mp (frac x hx).1
  have cut := cuts E.b ⟨Ioo_subset_Icc_self bs,C.v,⟨pos _ (by simp),by linarith [pos (1-C.v) (by simp)]⟩,
    C.w,⟨pos _ (by simp),by linarith [pos (1-C.w) (by simp)]⟩,C.crossing⟩
  have al := cut.order.1
  have lr := cut.order.2.1
  have rb := cut.order.2.2.1
  have short := cut.order.2.2.2
  let M := C.retainedSphereMarks (fun _ => ρ)
  have marks := spheres i E loc
  have keep {s : ℝ} (hs : E.L≤s) : M⊆K.curve '' E.D.retainedParams s := by
    rintro x ⟨⟨u,kept,rfl⟩,_⟩
    exact ⟨u,⟨⟨kept.1.1,kept.1.2.trans hs⟩,kept.2⟩,rfl⟩
  have distinct (x : Space) (hx : x∈M) : x≠K.curve E.a ∧ x≠K.curve l ∧ x≠K.curve r ∧ x≠K.curve E.b := by
    obtain ⟨⟨u,kept,rfl⟩,member⟩ := hx
    obtain ⟨j,hj,on⟩ := mem_iUnion₂.mp member
    obtain ⟨S⟩ := marks j (Finset.mem_of_mem_erase hj)
    obtain ⟨_,_,into,dis⟩ := S.rooms C.i C.site
    have ends {z : ℝ} (hz : z∈Icc l r) (eq : K.curve u=K.curve z) : False :=
      Set.disjoint_left.mp dis (into (E.D.localArc C.i C.site ⟨z,hz,rfl⟩)) (eq ▸ on)
    have turnA : E.a∈Icc E.a (E.a+1) := ⟨le_rfl,by linarith⟩
    have offA : K.curve E.a∉sphere (K.curve j) ρ := fun h =>
      ((S.source _ turnA).mp h).elim S.first.1.ne ((S.first.1.trans (S.first.2.trans S.last.1)).ne)
    exact ⟨fun eq => offA (eq ▸ on),ends (left_mem_Icc.mpr lr.le),ends (right_mem_Icc.mpr lr.le),
      (curve_distinct_short K (kept.1.2.trans_lt bs.1) (by linarith [kept.1.1])).symm⟩
  have misses {x y : ℝ} (gx : G.normal (K.curve x)=G.level) (gy : G.normal (K.curve y)=G.level)
      (xy : K.curve y≠K.curve x) (off : ∀ z∈M, z≠K.curve x ∧ z≠K.curve y) :
      Disjoint (edge (K.curve x) (K.curve y) '' Icc 0 1) M := by
    apply Set.disjoint_left.mpr
    intro z hz hm
    obtain ⟨u,_,hu⟩ := (keep le_rfl) hm
    obtain ⟨k,_,hk⟩ := hz
    exact third_point_off_secant G gx gy xy (hu ▸ (off z hm).1) (hu ▸ (off z hm).2) k (hu.trans hk.symm)
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
  have persistent := nearby_private_loop_motion_protecting_marks (nonplanar_of_knotted K knotted)
    al lr rb short cut.firstSimple cut.secondSimple cut.disjointLoops (C.retainedSphereMarks_closed (fun _ => ρ))
    (misses ga gl (curve_distinct_short K al (by linarith)) (fun z hz => ⟨(distinct z hz).1,(distinct z hz).2.1⟩))
    (misses gr gb (curve_distinct_short K rb (by linarith)) (fun z hz => (distinct z hz).2.2))
  have varying : ∀ᶠ s in 𝓝 E.b, _ := cq.continuousAt (x:=E.b) persistent
  refine ⟨C,G,cut,?_⟩
  filter_upwards [varying,use,return_marks_on_arms C,isOpen_Ioo.mem_nhds bs] with s compare move arms hs
  intro access
  obtain ⟨sc,tc⟩ := access.simpleClosures
  obtain ⟨B,bc,bi,bz,bl,br,ml,mr,bfix⟩ := compare sc tc
  obtain ⟨F,fc,fi,fz,ff,images⟩ := move M (C.retainedSphereMarks_closed _) (access.protect_retained (keep hs.1.le))
  let H (u : Time) := (B u).trans (F u)
  have side (e : Bool) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      H 1 (privateSidePoint K p e x)=F 1 (edge (C.physicalPath s e).endPoint (C.physicalPath s e).cutPoint x) :=
    congrArg (F 1) (oriented_marks (p:=p) (q:=q s) ml mr e hx)
  refine ⟨H,fc.comp (continuous_fst.prodMk bc),bi.comp (continuous_fst.prodMk fi),fun x => (congrArg (F 0) (bz x)).trans (fz x),?_,?_,?_,?_⟩
  · change ((F 1) ∘ (B 1)) '' _=_; rw [image_comp,bl]; exact (images false).1
  · change ((F 1) ∘ (B 1)) '' _=_; rw [image_comp,br]; exact (images true).1
  · intro e u
    exact (side e _ ⟨by linarith [u.property.2],by linarith [u.property.1]⟩).trans ((images e).2.2 u)
  · intro j hj
    obtain ⟨S⟩ := marks j (Finset.mem_of_mem_erase hj)
    obtain ⟨w₀,w₁,wp,wlt,w1,exactW⟩ := S.returning s (Ioo_subset_Icc_self hs)
    refine ⟨S,w₀,w₁,wp,wlt,w1,exactW,?_,?_⟩
    · intro u hu
      have kept : u∈E.D.retainedParams E.L := by rcases hu with h|h; exacts [h ▸ S.keepFirst,(show u=S.v from h) ▸ S.keepLast]
      have on := (S.source u ⟨kept.1.1,kept.1.2.trans (bs.1.trans short).le⟩).mpr hu
      have hm : K.curve u∈M := ⟨⟨u,kept,rfl⟩,mem_iUnion₂.mpr ⟨j,hj,on⟩⟩
      exact (congrArg (F 1) (bfix _ hm)).trans (ff 1 _ hm)
    · intro w hw
      have inW : w∈Icc (0:ℝ) 1 := by
        rcases hw with h|h
        · exact h ▸ ⟨wp.le,(wlt.trans w1).le⟩
        · exact (show w=w₁ from h) ▸ ⟨(wp.trans wlt).le,w1.le⟩
      obtain ⟨e,v,eq⟩ := arms j ρ S w inW ((exactW w).mpr hw)
      exact ⟨e,v,(side e _ ⟨by linarith [v.property.1],by linarith [v.property.2]⟩).trans (((images e).2.1 v).1.trans eq),eq⟩

theorem classified_multiple_loss_with_exact_cuts (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K) :
    ∃ a t j : ℝ, a∈Ico (0:ℝ) 1 ∧ Exposed K a ∧ GoodPlaneAnchor K a ∧ contact K a t ∧
      j∈physicalSites K a t ∧ Nonempty (ContactCase K a t j) ∧ (∃ k∈physicalSites K a t, k≠j) ∧
      ∀ ε>0, ∃ F : Event K, LocalizedLoss K a t j ε F ∧ ExactPrivateCuts F.D := by
  classical
  obtain ⟨a,t,i,ha,ex,good,ct,hi,all,⟨cases⟩,k,hk,ki⟩ := classified_multiple_loss_of_counterexample K knotted noHex
  have ruling : ContactRuling K a t := by
    cases cases with
    | single R _ | nondevelopable R _ _ _ | developableWithoutMovingFocus R _ _ _ | developableWithMovingFocus R _ _ _ => exact R
  obtain ⟨j,hj,each⟩ := fixed_site_with_exact_private_cuts knotted all good ruling
  have other : ∃ q∈physicalSites K a t, q≠j := by
    by_cases h : i=j
    · exact ⟨k,hk,h ▸ ki⟩
    · exact ⟨i,hi,h⟩
  refine ⟨a,t,j,ha,ex,good,ct,hj,?_,other,each⟩
  cases cases with
  | single _ only => exact False.elim (ki (only k hk))
  | nondevelopable R _ det reg => exact ⟨.nondevelopable R other det reg⟩
  | developableWithoutMovingFocus R _ det vert => exact ⟨.developableWithoutMovingFocus R other det vert⟩
  | developableWithMovingFocus R _ det focus => exact ⟨.developableWithMovingFocus R other det focus⟩

end
end Trefoil.OneHole.Extraction
