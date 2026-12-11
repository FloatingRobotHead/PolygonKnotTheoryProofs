import TrexagonCompat
import Trefoil.CappedSmoothing

namespace Trefoil.OneHole.Extraction
open Set Filter Metric EndpointBall
open scoped Topology
noncomputable section

open private fixed_image from SplitnessTransfer

private theorem frame_at_fixed_cap (K : AnalyticKnot) (np : ¬LiesInPlane K) {A B F : Space}
    (ind : LinearIndependent ℝ ![A-B,F-B]) {l h : ℝ} (lh : l<h) :
    ∃ s∈Ioo l h, LinearIndependent ℝ ![A-B,K.curve s-B,F-B] := by
  let W := Submodule.span ℝ (range ![A-B,F-B])
  have proper : W<⊤ := lt_top_iff_ne_top.mpr (by
    intro full
    have dim := finrank_span_eq_card ind
    change Module.finrank ℝ W=_ at dim
    rw [full,finrank_top,finrank_euclideanSpace_fin] at dim
    simp at dim)
  obtain ⟨φ,nz,vanish⟩ := W.exists_dual_map_eq_bot_of_lt_top proper inferInstance
  let N := LinearMap.toContinuousLinearMap φ
  have nn : N≠0 := fun eq => nz (LinearMap.ext fun x => congrArg (fun g : Space →L[ℝ] ℝ => g x) eq)
  obtain ⟨s,hs,off⟩ := ((Ioo_infinite lh).diff (finite_plane_hits K np N nn (N B) l h)).nonempty
  have nonmem : K.curve s-B∉W := by
    intro mem
    have zero : N (K.curve s-B)∈W.map φ := ⟨_,mem,rfl⟩
    rw [vanish,Submodule.mem_bot,map_sub,sub_eq_zero] at zero
    exact off ⟨Ioo_subset_Icc_self hs,zero⟩
  have three := linearIndependent_finSnoc.mpr ⟨ind,nonmem⟩
  let swap := Equiv.swap (1 : Fin 3) 2
  refine ⟨s,hs,?_⟩
  convert! three.comp swap swap.injective using 1
  funext j
  fin_cases j <;> rfl

theorem capped_closure_persistence (K : AnalyticKnot) (np : ¬LiesInPlane K) {r f b : ℝ}
    (rf : r<f) (fb : f<b) (span : b<r+1)
    (ind : LinearIndependent ℝ ![K.curve r-K.curve b,K.curve f-K.curve b])
    (safe : Disjoint (edge (K.curve b) (K.curve r) '' Ioo 0 1) (K.curve '' Icc r f))
    (rad : ∀ u∈Icc r f, dist (K.curve f) (K.curve b) ≤ dist (K.curve u) (K.curve b))
    {T : Set Space} (cl : IsClosed T)
    (off : Disjoint (cappedClosure K r f b) T)
    (far : ∀ x∈T, dist (K.curve f) (K.curve b) ≤ dist x (K.curve b)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,b), simpleClosure K p.1 p.2 →
      ∃ J : Space ≃ₜ Space, (∀ x∈T, J x=x) ∧
        J '' cappedClosure K r f b=cappedClosure K p.1 f p.2 ∧
        MapsClosureChord J K r b p.1 p.2 := by
  let A := K.curve r
  let B := K.curve b
  let F := K.curve f
  let cap (y : ℝ) := edge F (K.curve y) '' Icc (0:ℝ) 1
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have pt : A∉T := Set.disjoint_left.mp off (.inl (.inl ⟨r,left_mem_Icc.mpr rf.le,rfl⟩))
  have Aoff : A∉cap b := by
    rintro ⟨u,hu,eq⟩
    apply (linearIndependent_fin2.mp ind).2 (1-u)
    change (1-u) • (F-B)=A-B
    rw [←eq]; unfold edge; module
  have cop : IsClosed (cap b) := (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  obtain ⟨d,dp,ballOff⟩ := Metric.mem_nhds_iff.mp ((cl.union cop).isOpen_compl.mem_nhds (not_or.mpr ⟨pt,Aoff⟩))
  have neartail : ∀ᶠ y in 𝓝 b, ∀ x∈cap y, d/2≤dist x A := by
    filter_upwards [cf.continuousAt (x:=b) (ball_mem_nhds B (half_pos dp))] with y close
    rintro _ ⟨u,hu,rfl⟩
    have old : d≤dist (edge F (K.curve b) u) A := le_of_not_gt (fun bad =>
      ballOff (show edge F (K.curve b) u ∈ ball A d from bad) (.inr ⟨u,hu,rfl⟩))
    have diff : dist (edge F (K.curve b) u) (edge F (K.curve y) u)≤dist (K.curve y) B := by
      rw [dist_eq_norm, show edge F (K.curve b) u-edge F (K.curve y) u=u • (B-K.curve y) by unfold edge; dsimp [B]; module,
        norm_smul,Real.norm_of_nonneg hu.1,←dist_eq_norm,dist_comm B]
      exact mul_le_of_le_one_left dist_nonneg hu.2
    have tri := dist_triangle (edge F (K.curve b) u) (edge F (K.curve y) u) A
    have close' : dist (K.curve y) B<d/2 := close
    linarith
  obtain ⟨h,rh,trim⟩ := uniform_trim_at_start_of_local_clearance K (rf.trans fb) span (half_pos dp)
  obtain ⟨δ,δp,inside⟩ := Metric.mem_nhds_iff.mp (cf.continuousAt (x:=r) (ball_mem_nhds A (half_pos dp)))
  obtain ⟨s,⟨rs,sl⟩,basis⟩ := frame_at_fixed_cap K np ind (lt_min (lt_min rh rf) (show r<r+δ by linarith))
  obtain ⟨⟨sh,sf⟩,sd⟩ := (and_congr_left (fun _ => lt_min_iff)).mp (lt_min_iff.mp sl)
  have snear : dist (K.curve s) A<d/2 := inside (show s∈ball r δ by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr rs)]; linarith)
  let mid := K.curve '' Icc s f
  let Q := mid ∪ T
  have base := (trim s ⟨rs,sh⟩).self_of_nhds
  have radius (x) (inT : x∈T) : d≤dist x A := le_of_not_gt (fun bad =>
    ballOff (show x∈ball A d from bad) (.inl inT))
  have rev := EndpointBall.revClosedSegment A B
  have side : Disjoint (edge A B '' Icc 0 1) Q := by
    apply disjoint_union_right.mpr
    constructor
    · apply Set.disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨k,hk,eq⟩
      rcases hu.1.eq_or_lt with z|pos
      · exact curve_distinct_short K (rs.trans_le hk.1) (hk.2.trans_lt (fb.trans span)) (by simpa [←z,A,edge] using! eq)
      rcases hu.2.eq_or_lt with z|small
      · exact (curve_distinct_short K (hk.2.trans_lt fb) (by linarith [hk.1])).symm (by simpa [z,B,edge] using! eq)
      apply Set.disjoint_left.mp safe _ ⟨k,⟨rs.le.trans hk.1,hk.2⟩,rfl⟩
      exact ⟨1-u,⟨by linarith,by linarith⟩,(revEdge B A u).trans eq.symm⟩
    · rw [rev]
      exact off.mono_left subset_union_right
  have mv := TrimmedMotion.move_both_trimmed_ends A (K.curve s) B F Q
    ((isCompact_Icc.image cf).isClosed.union cl) ⟨_,.inl ⟨s,left_mem_Icc.mpr sf.le,rfl⟩⟩ basis
    (curve_distinct_short K rs (sf.trans (fb.trans span))) (curve_distinct_short K fb (by linarith)).symm
    (by rintro _ (⟨u,hu,rfl⟩|ht); exact base.2.2.1 u ⟨hu.1,hu.2.trans fb.le⟩; linarith [radius _ ht])
    (by rintro _ (⟨u,hu,rfl⟩|ht); exact rad u ⟨rs.le.trans hu.1,hu.2⟩; exact far _ ht) side
  have coords : Continuous (fun p : ℝ × ℝ => (K.curve p.1,K.curve p.2)) := (cf.comp continuous_fst).prodMk (cf.comp continuous_snd)
  have start := (trim s ⟨rs,sh⟩)
  have straighten (p : ℝ × ℝ) (ps : p.1<s) (after : f<p.2)
      (away : ∀ x∈cap p.2, d/2≤dist x A) (L : Space ≃ₜ Space)
      (fix : ∀ x∉ball A (d/2), L x=x)
      (source : ∀ u∈Icc s p.2, L (K.curve u)=K.curve u)
      (chord : ∀ u∈Icc (0:ℝ) 1, L (edge (K.curve p.2) (K.curve p.1) u)=edge (K.curve p.2) (K.curve p.1) u)
      (head : L '' (K.curve '' Icc p.1 s)=edge (K.curve p.1) (K.curve s) '' Icc 0 1) :
      L '' cappedClosure K p.1 f p.2=trimmedLoop K p.1 s f p.2 := by
    unfold cappedClosure cappedTail trimmedLoop
    rw [←Icc_union_Icc_eq_Icc ps.le sf.le,image_union]
    simp only [image_union,head]
    rw [fixed_image L (K.curve '' Icc s f) (fun _ ⟨u,hu,eq⟩ => eq ▸ source u ⟨hu.1,hu.2.trans after.le⟩),
      fixed_image _ _ (fun x hx => fix _ (not_lt_of_ge (away x hx))),
      fixed_image L (edge (K.curve p.2) (K.curve p.1) '' Icc 0 1) (fun _ ⟨u,hu,eq⟩ => eq ▸ chord u hu)]
  obtain ⟨J,jfix,js,jc,jh⟩ := base.2.2.2 (safe.mono_right (image_mono (show Ioc r s ⊆ Icc r f from fun _ h => ⟨h.1.le,h.2.trans sf.le⟩)))
  have jtrim := straighten (r,b) rs fb neartail.self_of_nhds J jfix js jc jh
  filter_upwards [start,continuous_snd.continuousAt (x:=(r,b)) neartail,
    (coords.continuousAt (x:=(r,b))) mv,(continuous_snd.continuousAt (x:=(r,b))) (eventually_gt_nhds fb)] with p st band moved fp
  intro sc
  obtain ⟨N,nfix,ns,nc,nh⟩ := st.2.2.2 (sc.mono_right (image_mono (show Ioc p.1 s ⊆ Icc p.1 p.2 from fun _ h => ⟨h.1.le,h.2.trans st.2.1.le⟩)))
  have ntrim := straighten p st.1 fp band N nfix ns nc nh
  obtain ⟨L,lfix,lin⟩ := moved
  have seg {X Y U V : Space} (g : ∀ u∈Icc (0:ℝ) 1, L (edge X Y u)=edge U V u) :
      L '' (edge X Y '' Icc 0 1)=edge U V '' Icc 0 1 := by rw [image_image]; exact image_congr g
  have ltrim : L '' trimmedLoop K r s f b=trimmedLoop K p.1 s f p.2 := by
    unfold trimmedLoop
    simp only [image_union]
    rw [seg (fun u hu => (lin u hu).1),fixed_image _ _ (fun x hx => lfix _ (.inl hx)),
      revClosedSegment (K.curve f) (K.curve b),revClosedSegment (K.curve f) (K.curve p.2),
      seg (fun u hu => (lin u hu).2.2),revClosedSegment (K.curve b) (K.curve r),
      revClosedSegment (K.curve p.2) (K.curve p.1),seg (fun u hu => (lin u hu).2.1)]
  refine ⟨(J.trans L).trans N.symm,?_,?_,?_⟩
  · intro x hx
    have outside : x∉ball A (d/2) := not_lt_of_ge ((half_le_self dp.le).trans (radius x hx))
    change N.symm (L (J x))=x
    rw [jfix _ outside,lfix _ (.inr hx)]
    exact N.symm_apply_eq.mpr (nfix _ outside).symm
  · change (N.symm ∘ L ∘ J) '' _=_
    rw [image_comp,image_comp,jtrim,ltrim,←ntrim,image_image]; simp
  · intro u hu
    have spec (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : 1-v∈Icc (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
    have j := jc _ (spec u hu)
    have n := nc _ (spec u hu)
    rw [revEdge] at j n
    change N.symm (L (J _))=_
    rw [j,(lin u hu).2.1]
    exact N.symm_apply_eq.mpr n.symm

end
end Trefoil.OneHole.Extraction
