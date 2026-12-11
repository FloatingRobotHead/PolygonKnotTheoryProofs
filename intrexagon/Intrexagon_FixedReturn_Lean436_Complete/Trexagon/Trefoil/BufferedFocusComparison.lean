import TrexagonCompat
import Trefoil.BufferedPhysicalSmoothing
import Trefoil.BufferedPrivateMarks
import Trefoil.AdverseFocusLaterSector

namespace Trefoil.FocusCases
open Set Metric Filter OneHole OneHole.Extraction PhysicalWall Tangle
open scoped Topology
noncomputable section

noncomputable def contactCenters (K : AnalyticKnot) (a t : ℝ) (I : Set ℝ) : Set Space :=
  (fun v : Space => v+K.curve t) '' sites K a t I

theorem tube_eq_centers {K : AnalyticKnot} {a t q : ℝ} (I : Set ℝ) (qp : 0≤q) :
    tube K a t I q=cthickening q (contactCenters K a t I) := by
  have cs := (finite_sites K a t I).isCompact
  have cc : IsCompact (contactCenters K a t I) := cs.image (continuous_id.add continuous_const)
  ext y
  rw [mem_tube,cs.cthickening_eq_biUnion_closedBall qp,cc.cthickening_eq_biUnion_closedBall qp]
  simp only [mem_iUnion,exists_prop,mem_closedBall]
  constructor
  · rintro ⟨v,hv,bd⟩
    exact ⟨v+K.curve t,⟨v,hv,rfl⟩,by simpa only [dist_eq_norm,show y-K.curve t-v=y-(v+K.curve t) by abel] using! bd⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,bd⟩
    exact ⟨v,hv,by simpa only [dist_eq_norm,show y-K.curve t-v=y-(v+K.curve t) by abel] using! bd⟩

structure BufferedIncidence {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (U V : Set Space) : Prop where
  earlySimple : simpleClosure K E.a (E.D.cut C.i).1
  lateSimple : simpleClosure K (E.D.cut C.i).2 E.b
  apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b)
  outside : Disjoint C.attachmentSectors
    ((K.curve '' Icc E.a (E.D.cut C.i).1 \ U) ∪ (K.curve '' Icc (E.D.cut C.i).2 E.b \ V))

theorem split_of_buffered_incidence {K : AnalyticKnot} {a t i p q ρ : ℝ} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    (ha : a∈Ico (0:ℝ) 1) (site : i∈physicalSites K a t) (loc : LocalizedLoss K a t i ρ E)
    (qpos : 0<q) (small : ρ<q/2) (rp : 0≤ρ)
    (aligned : Aligned (source K a t) (axis K a t)) (hit : K.curve i-K.curve t=p • axis K a t)
    (np : ¬LiesInPlane K) (noHex : ¬HasTrefoilHexagon K)
    (supply : ∃ᶠ z : Marks in 𝓝 (eventMarks E i), (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      Protected K a t p (4*q) z)
    (geometry : BufferedIncidence C (thickening q (contactCenters K a t (Ioc p 1)))
      (thickening q (contactCenters K a t (Ico 0 p)))) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  have active := C.active_site_eq loc
  subst i
  let I := Ioc p 1
  let J := Ico 0 p
  let U := thickening q (contactCenters K a t I)
  let V := thickening q (contactCenters K a t J)
  have incl (M : Set ℝ) : cthickening (q+q) (thickening q (contactCenters K a t M))⊆tube K a t M (4*q) := by
    rw [tube_eq_centers M (by positivity)]
    exact (cthickening_thickening_subset (add_nonneg qpos.le qpos.le) q (contactCenters K a t M)).trans
      (cthickening_mono (by linarith : q+q+q≤4*q) _)
  have span := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  obtain ⟨al,li,ir,rl⟩ := E.D.order C.i C.site
  have Lb := E.times.2.1.trans E.times.2.2.1
  have split := fixed_buffered_private_sphere np al (li.trans ir) (rl.trans Lb) span
    geometry.earlySimple geometry.lateSimple geometry.apart (U:=U) (V:=V) (m:=q) qpos.le qpos
    (supply.mono (by
      rintro z ⟨⟨G,cut⟩,safe⟩
      obtain ⟨H,r,pos,into,out⟩ := SpectatorEdit.protected_envelopes_split_from_last cut noHex safe
      exact ⟨cut.firstSimple,cut.secondSimple,H,r,pos,fun y h => into (h.imp_right (fun g => incl J g)),
        fun y h => out (h.imp_right (fun g => incl I g))⟩))
  have rooms := actual_spectator_rooms ha site loc (le_refl ρ) aligned hit
  have smallRoom (M : Set ℝ) : tube K a t M ρ ⊆ thickening q (contactCenters K a t M) := by
    rw [tube_eq_centers M rp]
    exact cthickening_subset_thickening' qpos (by linarith) _
  have earlyRoom : E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ⊆ K.curve '' Icc E.a (E.D.cut C.i).1 ∪ U := by
    rw [E.D.editedSource_early_image C.site]
    apply union_subset (fun y hy => Or.inl (image_mono (Set.sep_subset _ _) hy))
    intro y hy
    obtain ⟨j,hj,edge⟩ := mem_iUnion₂.mp hy
    obtain ⟨hj',ji⟩ := Finset.mem_filter.mp hj
    exact Or.inr (smallRoom I ((rooms j hj').2 ji (E.D.localEdge j hj' edge)))
  have lateRoom : E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ⊆ K.curve '' Icc (E.D.cut C.i).2 E.b ∪ V := by
    rw [E.D.editedSource_late_image C.site Lb.le]
    apply union_subset (fun y hy => Or.inl (image_mono (Set.sep_subset _ _) hy))
    intro y hy
    obtain ⟨j,hj,edge⟩ := mem_iUnion₂.mp hy
    obtain ⟨hj',ij⟩ := Finset.mem_filter.mp hj
    exact Or.inr (smallRoom J ((rooms j hj').1 ij (E.D.localEdge j hj' edge)))
  have near (s) (hs : s∈Icc (E.D.cut C.i).1 (E.D.cut C.i).2) : dist (K.curve s) (K.curve C.i)<ρ :=
    loc.support C.i (E.D.localArc C.i C.site ⟨s,hs,rfl⟩)
  have width : dist (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)<q :=
    (dist_triangle_right _ _ (K.curve C.i)).trans_lt (by
      have first := near _ (left_mem_Icc.mpr (li.trans ir).le)
      have last := near _ (right_mem_Icc.mpr (li.trans ir).le)
      linarith only [first,last,small])
  apply C.physical_split_with_buffered_edits caps (U:=U) (V:=V) isOpen_thickening isOpen_thickening width
  · apply geometry.outside.mono_right
    rintro y (⟨h,out⟩|⟨h,out⟩)
    · exact Or.inl ⟨(earlyRoom h).resolve_right out,out⟩
    · exact Or.inr ⟨(lateRoom h).resolve_right out,out⟩
  · obtain ⟨H,r,pos,into,out⟩ := split
    refine ⟨H,r,pos,?_,?_⟩
    · rintro y ((src|side)|room)
      · exact into ((lateRoom src).elim (fun h => Or.inl (Or.inl h))
          (fun h => Or.inr (self_subset_cthickening V h)))
      · exact into (Or.inl (Or.inr side))
      · exact into (Or.inr room)
    · rintro y ((src|side)|room)
      · exact out ((earlyRoom src).elim (fun h => Or.inl (Or.inl h))
          (fun h => Or.inr (self_subset_cthickening U h)))
      · obtain ⟨k,hk,eq⟩ := side
        exact out (Or.inl (Or.inr ⟨1-k,⟨sub_nonneg.mpr hk.2,by linarith [hk.1]⟩,
          (EndpointBall.revEdge _ _ _).trans eq⟩))
      · exact out (Or.inr room)

end
end Trefoil.FocusCases
