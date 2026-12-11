import TrexagonCompat
import Trefoil.ClassifiedFocusCoordinates
import Trefoil.ExactMarkedSmoothing

namespace Trefoil.FocusCases
open Set Metric Filter Cone OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section
open private event_cuts from PhysicalWallFixedEvent

private theorem exact_marks_near {K : AnalyticKnot} {a t i : ℝ} (span : t<a+1)
    {U : Set Marks} (around : U∈𝓝 ((a,i),(i,t))) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E → eventMarks E i∈U := by
  obtain ⟨d,dp,within⟩ := Metric.mem_nhds_iff.mp around
  obtain ⟨η,ep,close⟩ := localized_cut_parameters_near K span dp
  refine ⟨min η d,lt_min ep dp,?_⟩
  intro E loss
  apply within
  have ac := loss.anchor
  obtain rfl : a=E.a := ac.symm
  have loc := loss.mono (min_le_left η d)
  have near := close E.D loss.bracket.2.1.le loc.support i loss.active.1
  have ord := E.D.order i loss.active.1
  have cuts := (ord.2.1.trans ord.2.2.1).le
  have times := E.times
  have bt : dist E.b t<d := by
    rw [Real.dist_eq,abs_lt]; constructor <;>
      linarith only [loss.bracket.1,loss.bracket.2.2.2,min_le_right η d,times.2.1,times.2.2.1,times.2.2.2.1,times.2.2.2.2.1]
  exact max_lt (max_lt (by simpa [eventMarks] using! dp) (near _ (left_mem_Icc.mpr cuts)))
    (max_lt (near _ (right_mem_Icc.mpr cuts)) bt)

theorem aligned_exact_physical_split {K : AnalyticKnot} {a t i : ℝ}
    (R : ContactRuling K a t) (ha : a∈Ico (0:ℝ) 1) (ex : Exposed K a)
    (good : GoodPlaneAnchor K a) (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (loss : LossAtAllScales K a t i) (aligned : Aligned (source K a t) (axis K a t)) :
    ∃ j∈physicalSites K a t, ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t j ρ E ∧ C.i=j ∧ ExactPrivateCuts E.D ∧
      SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  have ht := loss.in_source_turn
  obtain ⟨j,site,exactEvents⟩ := fixed_site_with_exact_private_cuts kn loss good R
  refine ⟨j,site,?_⟩
  obtain ⟨x,hx,orig⟩ := site.2
  let u := (t-j)/(t-a)
  have tp := sub_pos.mpr ht.1
  have hu : u∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr site.1.2) tp,(div_lt_one tp).mpr (by linarith [site.1.1])⟩
  have mark : (1-u)*t+u*a=j := by dsimp [u]; field_simp [tp.ne'] <;> ring
  let p := 1-x
  have hp : p∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have hit : K.curve j-K.curve t=p • axis K a t := by rw [orig]; unfold p axis edge; module
  have inc : source K a t u=p • axis K a t := by simpa [source,mark] using! hit
  obtain ⟨e,ep,prot⟩ := nearby_private_protection K ha ht ex aligned hu hp inc
  dsimp only at prot
  rw [mark] at prot
  have swap : Continuous (fun z : Marks => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
  have safe : ∀ᶠ z : Marks in 𝓝 ((a,j),(j,t)), Protected K a t p e z :=
    (swap.continuousAt (x:=((a,j),(j,t)))).eventually prot
  obtain ⟨U,sub,ou,mem⟩ := _root_.mem_nhds_iff.mp safe
  obtain ⟨η,ηp,marks⟩ := exact_marks_near ht.2 (ou.mem_nhds mem)
  let q := e/4
  have qp : 0<q := by dsimp [q]; positivity
  have eq : 4*q=e := by dsimp [q]; ring
  let I := Ioc p 1
  let J := Ico 0 p
  let U := thickening q (contactCenters K a t I)
  let V := thickening q (contactCenters K a t J)
  have anchor : K.curve a∈U := self_subset_thickening qp _ ⟨K.curve a-K.curve t,
    ⟨⟨1,⟨hp.2,le_rfl⟩,by simp [axis]⟩,a,left_mem_Icc.mpr ht.1.le,rfl⟩,sub_add_cancel ..⟩
  have terminal : K.curve t∈V := self_subset_thickening qp _ ⟨K.curve t-K.curve t,
    ⟨⟨0,⟨le_rfl,hp.1⟩,by simp⟩,t,right_mem_Icc.mpr ht.1.le,rfl⟩,sub_add_cancel ..⟩
  obtain ⟨E₀,loc₀,_⟩ := exactEvents (q/4) (by positivity)
  have bound := actual_spectator_rooms ha site loc₀ (le_refl (q/4)) aligned hit
  have near (M : Set ℝ) : tube K a t M (q/4) ⊆ thickening q (contactCenters K a t M) := by
    rw [tube_eq_centers M (by positivity)]
    exact cthickening_subset_thickening' qp (by linarith) _
  have rooms (k) (hj : k∈physicalSites K a t) : (k < j → K.curve k∈U) ∧ (j < k → K.curve k∈V) := by
    have live := (loc₀.sites k).mpr hj
    have ord := E₀.D.order k live
    have cen := E₀.D.localArc k live (show K.curve k∈K.curve '' Icc _ _ from
      ⟨k,⟨ord.2.1.le,ord.2.2.1.le⟩,rfl⟩)
    exact ⟨fun h => near I ((bound k live).2 h cen),fun h => near J ((bound k live).1 h cen)⟩
  obtain ⟨δ,dp,free⟩ := labelled_sector_clearance ht.2 site (.inr (R.fans j ⟨site.1.1,site.1.2.trans ht.2⟩))
    isOpen_thickening isOpen_thickening anchor terminal rooms
  intro ρ pos
  let d := min (min ρ δ) (min (q/4) η)
  have dp' : 0<d := lt_min (lt_min pos dp) (lt_min (by positivity) ηp)
  obtain ⟨E,loc,cuts⟩ := exactEvents d dp'
  have ac : E.a=a := loc.anchor
  obtain ⟨C,caps⟩ := exposed_event_straight_caps E (ac.symm ▸ ex)
  have ci := C.active_site_eq loc
  have nearby := marks E (loc.mono ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨G,cutAt⟩ := cuts j loc.active.1
  have cut := cutAt E.b loc.active.2
  have freq : ∃ᶠ z : Marks in 𝓝 (eventMarks E j),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧ Protected K a t p (4*q) z := by
    apply ((event_cuts kn loc).and_eventually (ou.mem_nhds nearby)).mono
    intro z hz
    exact ⟨hz.1,eq.symm ▸ sub hz.2⟩
  refine ⟨E,C,loc.mono ((min_le_left ..).trans (min_le_left ..)),ci,cuts,?_⟩
  have bound : d≤q/4 := (min_le_right ..).trans (min_le_left ..)
  have small : d<q/2 := by linarith
  rw [←ci] at cut
  exact split_of_buffered_incidence C caps ha site loc qp small dp'.le aligned hit
    (nonplanar_of_knotted K kn) nh freq ⟨cut.firstSimple,cut.secondSimple,cut.disjointLoops,
      free E C (loc.mono ((min_le_left ..).trans (min_le_right ..)))⟩

end
end Trefoil.FocusCases
