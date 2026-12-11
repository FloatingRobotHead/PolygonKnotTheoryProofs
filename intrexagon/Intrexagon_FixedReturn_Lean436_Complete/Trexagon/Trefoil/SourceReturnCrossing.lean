import TrexagonCompat
import Trefoil.PhysicalRadialObstruction
import AlignedSpectatorClearance

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc
open private linear_part_of_box from Trefoil.PhysicalCrossingConvexHulls

private theorem smooth_return_frame {p : ℝ × ℂ} (hp : p.1∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 1 (bandMaterialFrame 0 1) p := by
  let f (q : ℝ × ℂ) := (q.1,q.2+Complex.ofReal ((1-2*q.1)/2))
  have reg : ContDiff ℝ 1 f := by
    apply contDiff_fst.prodMk
    exact contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).div_const 2))
  apply reg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt (x:=p) (isOpen_Ioo.mem_nhds hp)] with q hq
  refine Prod.ext rfl ?_
  change q.2+(1:ℝ) • crossingStrand 0 (projIcc 0 1 zero_le_one q.1)=_
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hq),one_smul]
  apply congrArg (q.2+·)
  apply Complex.ext <;> simp [crossingStrand]

theorem crossing_of_source_return_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (W : Space ≃ₜ Space) {r : ℝ} (rp : 0<r) (e : Bool)
    (inside : ∀ x∈C.componentTrace E.b e, ‖W x‖<r)
    (outside : ∀ x∈C.componentTrace E.b (!e), r<‖W x‖)
    (unique : {v∈Icc (0:ℝ) 1 | ‖W (edge (K.curve E.a) (K.curve E.b) v)‖=r}.Subsingleton)
    (regular : ∀ v∈Ioo (0:ℝ) 1, ‖W (edge (K.curve E.a) (K.curve E.b) v)‖=r →
      ∃ L : Space →L[ℝ] ℝ, HasStrictFDerivAt (fun x => ‖W x‖) L (edge (K.curve E.a) (K.curve E.b) v) ∧
        L (K.curve E.b-K.curve E.a)≠0) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t → AmbientIsotopic (E.D.family s) (E.D.family t) := by
  let P := K.curve E.a
  let Q := K.curve E.b
  let g (s : ℝ) := C.w+C.radius*(1-2*s)
  let G := (bandMaterialFrame 0 1).trans (C.box E.b)
  let A := G.trans W
  have rail (z : Time) : G (z.val,0)=edge P Q (g z.val) := by
    have h := (C.marks.self_of_nhds z).2.2.2
    rw [C.atEvent.1,C.atEvent.2.2,div_one] at h
    simpa [G,bandMaterialFrame,bandMaterialCoordinates,fullStrand,g,P,Q] using! h
  have proper (z : Time) : g z.val∈Ioo (0:ℝ) 1 := by
    simpa [g,C.atEvent.2.2] using! (C.marks.self_of_nhds z).2.1
  have tip (i : Bool) : G ((face i).val,0)∈C.componentTrace E.b i := by
    refine .inr ⟨1,?_⟩
    simp [endCap,G,bandMaterialFrame,bandMaterialCoordinates,fullStrand,C.atEvent.1]
  have lo := inside _ (tip e)
  have hi := outside _ (tip (!e))
  let f (s : ℝ) := ‖A (s,0)‖
  have limits : f 0<r ∧ r<f 1 ∨ r<f 0 ∧ f 1<r := by
    cases e
    · exact .inr ⟨hi,lo⟩
    · exact .inl ⟨lo,hi⟩
  have cont : Continuous f := A.continuous.norm.comp (continuous_id.prodMk continuous_const)
  obtain ⟨c,hc,level⟩ : r∈f '' Icc (0:ℝ) 1 := limits.elim
    (fun h => intermediate_value_Icc zero_le_one cont.continuousOn ⟨h.1.le,h.2.le⟩)
    (fun h => intermediate_value_Icc' zero_le_one cont.continuousOn ⟨h.2.le,h.1.le⟩)
  have ends : f 0≠r ∧ f 1≠r := limits.elim (fun h => ⟨h.1.ne,h.2.ne'⟩) (fun h => ⟨h.1.ne',h.2.ne⟩)
  have ci : c∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hc.1 (fun h => ends.1 (h.symm ▸ level)),
    lt_of_le_of_ne hc.2 (fun h => ends.2 (h ▸ level))⟩
  have center := rail ⟨c,hc⟩
  have lev : ‖W (edge P Q (g c))‖=r := by rw [←center]; exact level
  obtain ⟨L,dL,slope⟩ := regular _ (proper ⟨c,hc⟩) lev
  obtain ⟨V,hV⟩ := linear_part_of_box _ aff
  have smoothBox : ContDiff ℝ 1 (C.box E.b) := by
    have eq : (C.box E.b : (ℝ × ℂ) → Space) = (fun p => V p+C.box E.b 0) :=
      funext (fun p => by rw [hV]; abel)
    rw [eq]; exact V.contDiff.add contDiff_const
  have dG := (smoothBox.contDiffAt.comp (c,(0:ℂ)) (smooth_return_frame ci)).hasStrictFDerivAt_fderiv (by norm_num)
  have comp := (center.symm ▸ dL).comp (c,(0:ℂ)) dG
  have line : HasDerivAt (fun s : ℝ => (s,(0:ℂ))) (1,0) c :=
    (hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℂ))
  have dg : HasDerivAt g (-2*C.radius) c := by
    convert! (((hasDerivAt_const c 1).sub ((hasDerivAt_id c).const_mul 2)).const_mul C.radius).const_add C.w using 1 <;> ring
  have dr : HasDerivAt (fun s => G (s,0)) ((-2*C.radius) • (Q-P)) c := by
    apply ((dg.smul_const (Q-P)).const_add P).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ci] with s hs
    change G (s,0)=P+g s • (Q-P)
    rw [rail ⟨s,Ioo_subset_Icc_self hs⟩]; unfold edge; module
  have velocity := (dG.hasFDerivAt.comp_hasDerivAt c line).unique dr
  refine crossing_of_central_material_sphere C fan 1 A rp e ?_ ?_ ci ?_ comp ?_
  · intro x hx; simpa [A,G] using! inside x hx
  · intro x hx; simpa [A,G] using! outside x hx
  · intro z
    constructor
    · intro atZ
      have eqZ : ‖W (edge P Q (g z.val))‖=r := by rw [←rail z]; exact atZ
      have eq := unique ⟨Ioo_subset_Icc_self (proper z),eqZ⟩ ⟨Ioo_subset_Icc_self (proper ⟨c,hc⟩),lev⟩
      dsimp [g] at eq; nlinarith [C.positive]
    · intro h; rw [h]; exact level
  · change L ((fderiv ℝ (fun x => C.box E.b (bandMaterialFrame 0 1 x)) (c,(0:ℂ))) (1,0))≠0
    have vel : (fderiv ℝ (fun x => C.box E.b (bandMaterialFrame 0 1 x)) (c,(0:ℂ))) (1,0) = (-2*C.radius) • (Q-P) := velocity
    rw [vel,map_smul,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) C.positive.ne') slope

structure TransverseChordLevel (W : Space ≃ₜ Space) (r : ℝ) (P Q : Space) : Prop where
  unique : {v∈Icc (0:ℝ) 1 | ‖W (edge P Q v)‖=r}.Subsingleton
  regular : ∀ v∈Ioo (0:ℝ) 1, ‖W (edge P Q v)‖=r →
    ∃ L : Space →L[ℝ] ℝ, HasStrictFDerivAt (fun x => ‖W x‖) L (edge P Q v) ∧ L (Q-P)≠0

theorem TransverseChordLevel.reverse {W : Space ≃ₜ Space} {r : ℝ} {P Q : Space}
    (h : TransverseChordLevel W r P Q) : TransverseChordLevel W r Q P := by
  have rev (v : ℝ) : edge Q P v=edge P Q (1-v) := by unfold edge; module
  constructor
  · intro x hx y hy
    obtain ⟨hx,sx⟩ := hx
    obtain ⟨hy,sy⟩ := hy
    have mem {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : 1-u∈Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have eq := h.unique ⟨mem hx,rev x ▸ sx⟩ ⟨mem hy,rev y ▸ sy⟩
    linarith only [eq]
  · intro v hv level
    rw [rev] at level ⊢
    obtain ⟨L,der,nz⟩ := h.regular (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ level
    exact ⟨L,der,by rwa [←neg_sub Q P,map_neg,neg_ne_zero]⟩

private theorem sphere_on_clear_source_cone {S T : Set Space} {P Q : Space}
    (cs : IsCompact S) (ct : IsCompact T) (pS : P∈S) (qT : Q∈T)
    (clear : Disjoint (AlignedCut.sweep P S) T) :
    ∃ W : Space ≃ₜ Space, (∀ x∈S, ‖W x‖<1) ∧ (∀ x∈T, 1<‖W x‖) ∧ TransverseChordLevel W 1 P Q := by
  let F := Homeomorph.subRight P
  have axis (x : Space) (v : ℝ) : F (edge P x v)=v • F x := by
    change edge P x v-P=v • (x-P); unfold edge; module
  have dis : Disjoint (radial (F '' S)) (F '' T) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨v,_⟩,⟨hv,⟨x,hx,rfl⟩⟩,rfl⟩ ⟨y,hy,eq⟩
    exact Set.disjoint_left.mp clear ⟨v,hv,x,hx,F.injective (eq.trans (axis x v).symm)⟩ hy
  obtain ⟨H,low,high,zero,hom,smooth⟩ := sphere_of_clear_radial_contraction (cs.image F.continuous)
    (ct.image F.continuous) ⟨P,pS,sub_self _⟩ dis
  let W := F.trans H
  have inside (x) (hx : x∈S) : ‖W x‖<1 := mem_ball_zero_iff.mp (low (mem_image_of_mem F hx))
  have outside (x) (hx : x∈T) : 1<‖W x‖ := lt_of_not_ge
    (fun h => high (mem_image_of_mem F hx) (mem_closedBall_zero_iff.mpr h))
  let k := ‖W Q‖
  have kp : 0<k := zero_lt_one.trans (outside Q qT)
  have value (v : ℝ) (hv : 0≤v) : ‖W (edge P Q v)‖=v*k := by
    change ‖H (F (edge P Q v))‖=_
    rw [axis]
    rcases hv.eq_or_lt with h|h
    · rw [←h,zero_smul,zero,norm_zero,zero_mul]
    · rw [hom _ _ h,norm_smul,Real.norm_of_nonneg hv]; rfl
  refine ⟨W,inside,outside,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hx,lx⟩ := hx
    obtain ⟨hy,ly⟩ := hy
    exact mul_right_cancel₀ kp.ne' (((value x hx.1).symm.trans lx).trans (ly.symm.trans (value y hy.1)))
  · intro v hv atV
    let X := edge P Q v
    have nz : F X≠0 := by
      intro h
      change ‖H (F X)‖=1 at atV
      simp [h,zero] at atV
    have der := ((smooth (F X) nz).comp X (show ContDiffAt ℝ 1 F X from
      contDiffAt_id.sub contDiffAt_const)).hasStrictFDerivAt_fderiv (by norm_num)
    have path : HasDerivAt (edge P Q) (Q-P) v := by
      have e : edge P Q=(fun s : ℝ => P+s • (Q-P)) := funext (fun s => by unfold edge; module)
      rw [e]; simpa using! ((hasDerivAt_id v).smul_const (Q-P)).const_add P
    have linear : HasDerivAt (fun s : ℝ => ‖W (edge P Q s)‖) k v :=
      (by simpa using! (hasDerivAt_id v).mul_const k : HasDerivAt (fun s : ℝ => s*k) k v).congr_of_eventuallyEq
        ((eventually_gt_nhds hv.1).mono (fun s pos => value s pos.le))
    have along := HasFDerivAt.comp_hasDerivAt (l:=fun x => ‖W x‖) (f:=edge P Q) v der.hasFDerivAt path
    exact ⟨_,der,(along.unique linear) ▸ kp.ne'⟩

noncomputable def sourcePole {K : AnalyticKnot} (E : CrossingWindow K) (e : Bool) :=
  K.curve (if e then E.b else E.a)

private theorem pole_mem {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E)
    (e : Bool) : sourcePole E e∈C.componentTrace E.b e := by
  have bounds := (C.feet_order.self_of_nhds.1 e).2
  apply Or.inl; apply Or.inr
  cases e
  · exact ⟨0,⟨le_rfl,bounds.1.le⟩,by simp [sourcePole,edge]⟩
  · exact ⟨1,⟨bounds.2.le,le_rfl⟩,by simp [sourcePole,edge]⟩

theorem crossing_of_clear_source_pole {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (e : Bool) (clear : Disjoint (AlignedCut.sweep (sourcePole E e) (C.componentTrace E.b e))
      (C.componentTrace E.b (!e))) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t → AmbientIsotopic (E.D.family s) (E.D.family t) := by
  have compact (j : Bool) : IsCompact (C.componentTrace E.b j) := by
    obtain ⟨embed,trace⟩ := C.smoothingCircles_trace.self_of_nhds.1 j
    exact trace ▸ isCompact_range embed.continuous
  obtain ⟨W,low,high,level⟩ := sphere_on_clear_source_cone (compact e) (compact (!e)) (pole_mem C e)
    (pole_mem C (!e)) clear
  have forward : TransverseChordLevel W 1 (K.curve E.a) (K.curve E.b) := by
    cases e
    · exact level
    · exact level.reverse
  exact crossing_of_source_return_sphere C fan aff W one_pos e low high forward.unique forward.regular

theorem loss_forces_source_pole_hits {K : AnalyticKnot} (E : Event K)
    (fan : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow, ∀ e : Bool,
      ∃ x∈C.componentTrace E.b e, ∃ v∈Ioo (0:ℝ) 1,
        edge (sourcePole E.toCrossingWindow e) x v∈C.componentTrace E.b (!e) := by
  obtain ⟨C,aff⟩ := marked_crossing_chart_affine_center E.toCrossingWindow fan
  refine ⟨C,?_⟩
  intro e
  have hit : ¬Disjoint (AlignedCut.sweep (sourcePole E.toCrossingWindow e) (C.componentTrace E.b e))
      (C.componentTrace E.b (!e)) := fun clear => Event.no_crossing_isotopy E (crossing_of_clear_source_pole C fan aff e clear)
  obtain ⟨_,⟨v,hv,x,hx,rfl⟩,other⟩ := Set.not_disjoint_iff.mp hit
  have dis : Disjoint (C.componentTrace E.b e) (C.componentTrace E.b (!e)) := by
    cases e
    · exact C.componentTraces_disjoint.self_of_nhds
    · exact C.componentTraces_disjoint.self_of_nhds.symm
  refine ⟨x,hx,v,⟨lt_of_le_of_ne hv.1 ?_,lt_of_le_of_ne hv.2 ?_⟩,other⟩
  · rintro rfl; apply Set.disjoint_left.mp dis (pole_mem C e); simpa [edge] using! other
  · rintro rfl; apply Set.disjoint_left.mp dis hx; simpa [edge] using! other

end
end Trefoil.OneHole.Extraction
