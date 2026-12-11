import TrexagonCompat
import Trefoil.IsolatedBandSphere
import FocusPhysicalLabelledSplit
import RegularAffineExposed
import FocusCasesSpectatorClearance
import Trefoil.AdverseBufferedClearance
import Trefoil.AdverseFocusLaterSector
import StationarySingleSmoothing

namespace Trefoil.FocusCases
open Set Metric Filter Cone OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section
open private nonzero_of_model from Trefoil.IsolatedBandSphere
open private terminal_width from Trefoil.AdverseFocusLaterSector
open private affine_edge_image from Trefoil.AdverseFocusSectorSelection
open private opposite_sides_disjoint from TransferGeometry
open private reverse_open_edge closedArc_open_side from Trefoil.SingleSiteCornerSplit

private theorem original_end_tangent {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c s x : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (G : LateralHit (affineKnot K F) s x D.apexLevel) :
    LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve s] := by
  have dp := D.apex_inside.1.trans D.apex_inside.2
  let e : Space := !₂[1,0,0]
  have ed : F.linear (K.curve t-K.curve a)=D.endLevel • e := by
    have h : F.linear (K.curve t-K.curve a)=(affineKnot K F).curve t-(affineKnot K F).curve a := by
      change _=F _-F _
      rw [affine_formula F (K.curve t),affine_formula F (K.curve a),map_sub]; abel
    rw [h,lateral_at_rail D.anchor,lateral_at_rail D.terminal]
    ext j; fin_cases j <;> simp [toSpace,e,PiLp.sub_apply,PiLp.smul_apply]
  apply Fintype.linearIndependent_iff.mpr
  intro k h j
  have h' := congrArg F.linear h
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,map_add,map_smul,ed,
    ←affineKnot_deriv,smul_smul] at h'
  have zero := Fintype.linearIndependent_iff.mp G.axis_independent ![k 0*D.endLevel,k 1] (by
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using! h')
  fin_cases j
  · exact (mul_eq_zero.mp (zero 0)).resolve_right dp.ne'
  · exact zero 1

private theorem ordinary_edges_miss {K : AnalyticKnot} {a t c j x : ℝ}
    (D : FocalInteriorGeometry K a t c) (G : LateralHit K j x D.apexLevel)
    {L R b v w s k : ℕ → ℝ} {z : ℝ}
    (l0 : Tendsto L atTop (𝓝 0)) (r0 : Tendsto R atTop (𝓝 0))
    (bt : Tendsto b atTop (𝓝 t)) (sj : Tendsto s atTop (𝓝 j))
    (kz : Tendsto k atTop (𝓝 z)) (zp : 0<z) (ku : ∀ n,k n≤1)
    (ln : ∀ n,L n<0) (rp : ∀ n,0<R n) (vf : ∀ n,v n∈Icc 0 1) (wf : ∀ n,0<w n)
    (cross : ∀ n,edge (K.curve (c+L n)) (K.curve (c+R n)) (v n)=w n • K.curve (b n)) :
    ∀ᶠ n in atTop, edge (K.curve a) (K.curve (c+L n)) (k n)≠K.curve (s n) ∧
      edge (K.curve (b n)) (K.curve (c+R n)) (k n)≠K.curve (s n) := by
  obtain ⟨M,mp,width⟩ := terminal_width D l0 r0 bt ln rp vf wf cross
  obtain ⟨N,np,quad⟩ := lateral_quadratic_height_bound D.terminal
  have b0 : Tendsto (fun n => b n-t) atTop (𝓝 0) := by simpa using! bt.sub_const t
  have s0 : Tendsto (fun n => s n-j) atTop (𝓝 0) := by simpa using! sj.sub_const j
  have sign : 0<(-1)*D.apex.vertical 0 := by linarith [D.adverse]
  have gap {h : ℕ → ℝ} (h0 : Tendsto h atTop (𝓝 0)) (hn : ∀ n,h n≠0) :
      ∀ᶠ n in atTop, ∀ outer : Space, |outer 1|≤M*(h n)^2 →
        |outer 2|≤(N*M^2)*(h n)^4 → edge outer (K.curve (c+h n)) (k n)≠K.curve (s n) := by
    obtain ⟨r,rr,g⟩ := focal_connector_lateral_height_gap D.apex G (.inr rfl) sign mp.le
      (show 0≤N*M^2 by positivity) (half_pos zp)
    have h' : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall hn⟩
    filter_upwards [h'.eventually g,kz.eventually (Ioi_mem_nhds (half_lt_self zp)),
      s0.eventually (ball_mem_nhds 0 rr)] with n gn kn sn
    intro outer yy zz eq
    have reg : regularizedFocalPoint K c (-1) 0 (h n)=K.curve (c+h n) := by
      ext d; fin_cases d <;> simp [regularizedFocalPoint]
    have bad := gn outer 0 (k n) (s n-j) yy zz le_rfl ⟨kn.le,ku n⟩
      (by simpa [mem_ball,Real.dist_eq] using! sn)
    rw [reg,add_sub_cancel,eq] at bad
    simpa using! bad rfl
  have base : K.curve a=0 := by rw [lateral_at_rail D.anchor]; ext d; fin_cases d <;> rfl
  filter_upwards [width,b0.eventually quad,gap l0 (fun n => (ln n).ne),gap r0 (fun n => (rp n).ne')] with n wide zlim left right
  rw [add_sub_cancel] at zlim
  refine ⟨left _ (by rw [base]; simp; positivity) (by rw [base]; simp; positivity),right _ wide.1 ?_⟩
  calc |K.curve (b n) 2| ≤ N*|K.curve (b n) 1|^2 := by simpa using! zlim
       _ ≤ N*(M*(R n)^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) wide.1 _) np.le
       _ = _ := by ring

theorem FocalInteriorGeometry.private_side_clearance {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space}
    {a t c : ℝ} (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (ha : a∈Ico (0:ℝ) 1) (span : t<a+1) (ex : Exposed K a) (site : c∈physicalSites K a t)
    (late : Bool) :
    ∃ ε>0, ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E → dist (eventMarks E c) ((a,c),(c,t))<ε →
      Disjoint (edge (K.curve (if late then E.b else E.a))
        (K.curve (if late then (E.D.cut c).2 else (E.D.cut c).1)) '' Ioo 0 1)
        (K.curve '' (Icc E.a (E.D.cut c).1 ∪ Icc (E.D.cut c).2 E.b)) := by
  obtain ⟨ra,ap,da,dap,ends⟩ := localized_sectors_and_sides_avoid_endpoints K site
    (original_end_tangent D D.anchor) (original_end_tangent D D.terminal)
  obtain ⟨rc,cp,dc,dcp,focus⟩ := localized_sectors_and_sides_at_site K span (D.active_observation ha span ex)
  by_contra! bad
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ep (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (n : ℕ) := bad (ε n) (ep n)
  choose E C loc marks unclean using pick
  have fail (n : ℕ) : ∃ s∈Icc (E n).a ((E n).D.cut c).1 ∪ Icc ((E n).D.cut c).2 (E n).b,
      ∃ k∈Ioo (0:ℝ) 1, K.curve s = edge (K.curve (if late then (E n).b else (E n).a))
      (K.curve (if late then ((E n).D.cut c).2 else ((E n).D.cut c).1)) k := by
    obtain ⟨_,⟨k,hk,rfl⟩,⟨s,hs,h⟩⟩ := not_disjoint_iff.mp (unclean n)
    exact ⟨s,hs,k,hk,h⟩
  choose s hs k hk eq using fail
  have ac (n : ℕ) : (E n).a=a := (loc n).anchor
  have ord (n : ℕ) := (E n).D.order c (loc n).active.1
  have bounds (n : ℕ) : s n∈Icc a ((E n).b) := by
    have o := ord n
    have m := (E n).times
    rcases hs n with h|h <;> constructor <;>
      linarith only [h.1,h.2,ac n,o.1,o.2.1,o.2.2.1,o.2.2.2,m.2.1,m.2.2.1]
  obtain ⟨q,hq,φ,inc,conv⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=fun n => (s n,k n)) (fun n => show (s n,k n)∈Icc a (a+1) ×ˢ Icc (0:ℝ) 1 from
      ⟨⟨(bounds n).1,(bounds n).2.trans (by
        have m := (E n).times
        linarith only [ac n,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2])⟩,Ioo_subset_Icc_self (hk n)⟩)
  let j := q.1
  let z := q.2
  have sj : Tendsto (s ∘ φ) atTop (𝓝 j) := (continuous_fst.tendsto q).comp conv
  have kz : Tendsto (k ∘ φ) atTop (𝓝 z) := (continuous_snd.tendsto q).comp conv
  have el := lim.comp inc.tendsto_atTop
  have ml : Tendsto (fun n => eventMarks (E (φ n)) c) atTop (𝓝 ((a,c),(c,t))) := by
    apply Metric.tendsto_nhds.mpr
    intro r pos
    exact (el.eventually (Iio_mem_nhds pos)).mono (fun n h => (marks (φ n)).trans h)
  let b (n : ℕ) := (E (φ n)).b
  let l (n : ℕ) := ((E (φ n)).D.cut c).1
  let r (n : ℕ) := ((E (φ n)).D.cut c).2
  have bt : Tendsto b atTop (𝓝 t) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ml
  have ll : Tendsto l atTop (𝓝 c) := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp ml
  have rr : Tendsto r atTop (𝓝 c) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ml
  have boundsJ : j∈Icc a t := ⟨hq.1.1,le_of_tendsto_of_tendsto' sj bt (fun n => (bounds (φ n)).2)⟩
  have direct (n : ℕ) (X : Space) : K.curve (s n)∈
      stripWithSide X (K.curve (E n).a) (K.curve ((E n).D.cut c).1) 0 0 ∪
      stripWithSide X (K.curve (E n).b) (K.curve ((E n).D.cut c).2) 0 0 := by
    rw [eq n]
    cases late
    · exact Or.inl (Or.inr ⟨k n,hk n,rfl⟩)
    · exact Or.inr (Or.inr ⟨k n,hk n,rfl⟩)
  have ej : j≠a ∧ j≠t := by
    have away : ∀ᶠ n in atTop, s (φ n)∉Icc a (a+ra) ∪ Icc (t-ra) (b n) := by
      filter_upwards [el.eventually (Iio_mem_nhds dap)] with n small
      change ε (φ n)<da at small
      intro into
      have safe := ends _ ((loc (φ n)).mono small.le) 0 (left_mem_Icc.mpr zero_le_one) 0 0 zero_lt_one
      apply disjoint_left.mp safe (direct (φ n) _)
      exact ⟨s (φ n),by simpa only [ac] using! into,rfl⟩
    constructor
    · intro ja
      obtain ⟨n,out,near⟩ := (away.and (sj.eventually (Iio_mem_nhds (by linarith : j<a+ra)))).exists
      exact out (Or.inl ⟨(bounds _).1,near.le⟩)
    · intro jt
      obtain ⟨n,out,near⟩ := (away.and (sj.eventually (Ioi_mem_nhds (by linarith : t-ra<j)))).exists
      exact out (Or.inr ⟨near.le,(bounds _).2⟩)
  have jc : j≠c := by
    intro same
    obtain ⟨n,small,near⟩ := ((el.eventually (Iio_mem_nhds dcp)).and
      (sj.eventually (Ioo_mem_nhds (by linarith : c-rc<j) (by linarith : j<c+rc)))).exists
    obtain ⟨v,hv,w,hw,cross,avoid⟩ := focus _ ((loc (φ n)).mono (show ε (φ n)<dc from small).le)
    apply disjoint_left.mp (avoid 0 0 zero_lt_one) (direct (φ n) _)
    refine ⟨s (φ n),⟨Ioo_subset_Icc_self near,?_⟩,rfl⟩
    intro both
    exact (hs (φ n)).elim (fun h => (not_lt_of_ge h.2) both.1) (fun h => (not_lt_of_ge h.1) both.2)
  let K' := affineKnot K F
  let u := if late then t else a
  have kc := (K'.analytic.contDiff (n:=1)).continuous
  have outLim : Tendsto (fun n => K'.curve (if late then b n else a)) atTop (𝓝 (K'.curve u)) := by
    cases late
    · exact tendsto_const_nhds
    · exact (kc.tendsto t).comp bt
  have cutLim : Tendsto (fun n => K'.curve (if late then r n else l n)) atTop (𝓝 (K'.curve c)) := by
    cases late
    · exact (kc.tendsto c).comp ll
    · exact (kc.tendsto c).comp rr
  have affineEq (n : ℕ) : K'.curve (s (φ n))=edge (K'.curve (if late then b n else a))
      (K'.curve (if late then r n else l n)) (k (φ n)) := by
    simpa only [affine_edge_image,ac,b,r,l] using! congrArg F (eq (φ n))
  have hlim : K'.curve j=edge (K'.curve u) (K'.curve c) z :=
    tendsto_nhds_unique_of_eventuallyEq ((kc.tendsto j).comp sj)
      (((tendsto_const_nhds.sub kz).smul outLim).add (kz.smul cutLim)) (Eventually.of_forall affineEq)
  have distinct {v₁ v₂ : ℝ} (h₁ : v₁∈Icc a t) (h₂ : v₂∈Icc a t) (ne : v₁≠v₂) :
      K'.curve v₁≠K'.curve v₂ := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact (curve_distinct_short K' h (by linarith [h₁.1,h₂.2])).symm
    · exact curve_distinct_short K' h (by linarith [h₂.1,h₁.2])
  have neqOuter : K'.curve j≠K'.curve u := by
    cases late
    · exact distinct boundsJ (left_mem_Icc.mpr (site.1.1.trans site.1.2).le) ej.1
    · exact distinct boundsJ (right_mem_Icc.mpr (site.1.1.trans site.1.2).le) ej.2
  have neqCut := distinct boundsJ (Ioo_subset_Icc_self site.1) jc
  have zz : z∈Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hq.2.1 ?_,lt_of_le_of_ne hq.2.2 ?_⟩
    · intro eqz; exact neqOuter (by simpa [←show (0:ℝ)=z from eqz,edge] using! hlim)
    · intro eqz; exact neqCut (by simpa [show z=1 from eqz,edge] using! hlim)
  let y := if late then D.endLevel else 0
  let x := (1-z)*y+z*D.apexLevel
  have uat : K'.curve u=toSpace (y,0,0) := by
    cases late
    · exact lateral_at_rail D.anchor
    · exact lateral_at_rail D.terminal
  have jat : K'.curve j=toSpace (x,0,0) := by
    rw [hlim,uat,D.apex.at_rail]
    ext d; fin_cases d <;> simp [x,toSpace,edge,PiLp.add_apply,PiLp.smul_apply]
  have xp : x∈Ioo 0 D.endLevel := by
    have w := D.apex_inside
    cases late <;> dsimp [x,y] <;> constructor <;>
      nlinarith only [w.1,w.2,zz.1,zz.2,mul_pos zz.1 w.1,mul_pos (sub_pos.mpr zz.2) w.1,
        mul_pos zz.1 (sub_pos.mpr w.2),mul_pos (sub_pos.mpr zz.2) (sub_pos.mpr w.2)]
  obtain ⟨G⟩ := D.ordinary j x ⟨boundsJ.1.lt_of_ne ej.1.symm,boundsJ.2.lt_of_ne ej.2⟩ xp
    (fun h => neqCut (jat.trans ((congrArg (fun y => toSpace (y,0,0)) h).trans D.apex.at_rail.symm))) jat
  have base : K'.curve a=0 := by rw [lateral_at_rail D.anchor]; ext d; fin_cases d <;> rfl
  have cross (n : ℕ) : edge (K'.curve (l n)) (K'.curve (r n)) (C (φ n)).v=(C (φ n)).w • K'.curve (b n) := by
    have h := congrArg F (C (φ n)).crossing
    simp only [affine_edge_image,(C (φ n)).active_site_eq (loc (φ n)),ac] at h
    change _=edge (K'.curve a) (K'.curve (b n)) _ at h
    simpa only [base,edge,smul_zero,zero_add] using! h
  have miss := ordinary_edges_miss D G (L:=fun n => l n-c) (R:=fun n => r n-c)
    (by simpa using! ll.sub_const c) (by simpa using! rr.sub_const c) bt sj kz zz.1 (fun n => (hk (φ n)).2.le)
    (fun n => sub_neg.mpr (ord (φ n)).2.1) (fun n => sub_pos.mpr (ord (φ n)).2.2.1)
    (fun n => Ioo_subset_Icc_self (C (φ n)).event_crossing_parameters.1)
    (fun n => (C (φ n)).event_crossing_parameters.2.1) (by simpa only [add_sub_cancel] using! cross)
  obtain ⟨n,h₁,h₂⟩ := miss.exists
  simp only [add_sub_cancel,Function.comp_apply] at h₁ h₂
  cases late
  · exact h₁ (affineEq n).symm
  · exact h₂ (affineEq n).symm

theorem FocalInteriorGeometry.selected_focus_has_split_smoothing
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    (selected : Chunk9.Selected K a t c) :
    ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E ∧ C.i=c ∧
      SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨E₀,loc₀⟩ := selected.loss 1 zero_lt_one
  have span := loc₀.bracket.2.2.1.trans E₀.times.2.2.2.2.2
  rw [show E₀.a=a from loc₀.anchor] at span
  have side := D.private_side_clearance selected.anchor span selected.exposed selected.active
  obtain ⟨u,up,left⟩ := side false
  obtain ⟨v,vp,right⟩ := side true
  intro ρ pos
  obtain ⟨E,C,loc,ci,marks,compare⟩ := D.buffered_split_at_selected_focus selected.anchor
    ⟨D.apex_time.1.trans D.apex_time.2,span⟩ selected.exposed knotted noHex selected.active selected.loss
    (min (min u v) ρ) (lt_min (lt_min up vp) pos)
  have lu := (min_le_left (min u v) ρ).trans (min_le_left u v)
  have lv := (min_le_left (min u v) ρ).trans (min_le_right u v)
  have lefte := left E C (loc.mono lu) (marks.trans_le lu)
  have righte := right E C (loc.mono lv) (marks.trans_le lv)
  refine ⟨E,C,loc.mono (min_le_right ..),ci,?_⟩
  subst c
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let S := K.curve '' Icc E.a l
  let T := K.curve '' Icc r E.b
  rw [image_union] at lefte righte
  have early : Disjoint (edge (K.curve l) (K.curve E.a) '' Ioo 0 1) (S∪T) :=
    lefte.mono_left (reverse_open_edge _ _)
  have late : Disjoint (edge (K.curve E.b) (K.curve r) '' Ioo 0 1) (S∪T) := righte
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have lr := li.trans ir
  have Lb := E.times.2.1.trans E.times.2.2.1
  have rb := rL.trans Lb
  have turn := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  have arcs : Disjoint S T := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨j,hj,eq⟩
    exact curve_distinct_short K (hs.2.trans_lt (lr.trans_le hj.1)) (by linarith [hs.1,hj.2]) eq
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have inLR : E.b∈Icc E.L E.R := ⟨Lb.le,(E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind := E.D.transverse C.i C.site E.b ⟨inLR,C.v,hv,C.w,hw,C.crossing⟩
  have sides := (opposite_sides_disjoint hv hw C.crossing ind).mono
    (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)
  apply compare (early.mono_right subset_union_left) (late.mono_right subset_union_right)
  rw [closedArc_open_side K al.le,closedArc_open_side K rb.le]
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨arcs,(late.mono_right subset_union_left).symm⟩,
    disjoint_union_right.mpr ⟨early.mono_right subset_union_right,sides⟩⟩

theorem FocalInteriorGeometry.selected_focus_split_on_both_resolutions
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    (selected : Chunk9.Selected K a t c) :
    ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E ∧ C.i=c ∧
      ∃ (Q : Space ≃ₜ Space) (r x y : ℝ), 0<r ∧ x∈Ioo E.p E.b ∧ y∈Ioo E.b E.q ∧
        IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
        ∀ s∈({x,y}:Set ℝ), MapsTo Q (C.componentTrace s true) (ball 0 r) ∧
          MapsTo Q (C.componentTrace s false) (closedBall 0 r)ᶜ ∧
          bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
            C.componentTrace s false ∪ C.componentTrace s true := by
  intro ρ pos
  obtain ⟨E,C,loc,ci,split⟩ := D.selected_focus_has_split_smoothing knotted noHex selected ρ pos
  exact ⟨E,C,loc,ci,C.same_sphere_on_both_resolutions_label true split⟩

theorem FocalInteriorGeometry.trefoil_of_split_unknot_band_sphere_near
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (knotted : ¬IsUnknot (range K.curve)) (selected : Chunk9.Selected K a t c)
    {ρ : ℝ} (pos : 0<ρ)
    (sphere_of_unknot : ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E → C.i=c → ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b → IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s true)) (range (C.smoothingCircle s false)) →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) :
    HasTrefoilHexagon K := by
  by_contra noHex
  obtain ⟨E,C,loc,ci,Q,r,rp,ins,out⟩ := D.selected_focus_has_split_smoothing knotted noHex selected ρ pos
  have hb : E.b∈Ioo E.a (E.a+1) := ⟨E.times.1.trans (E.times.2.1.trans E.times.2.2.1),
    E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)⟩
  have exposed : Exposed K E.a := (show E.a=a from loc.anchor).symm ▸ selected.exposed
  obtain ⟨fan⟩ := Slide.sourceFan_exists K E.anchor hb exposed
    (Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K E.anchor hb) (event_nontangent E))
  have left : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds E.times.2.2.1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have right : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds E.times.2.2.2.1).filter_mono nhdsWithin_le_nhds)
  have model := C.local_tangle.filter_mono (nhdsWithin_mono _ (show Iio E.b⊆{E.b}ᶜ from fun _ h => ne_of_lt h))
  have safe := C.fixed_sphere_near_event_label true Q r ins out
  obtain ⟨s,supply,hs,ms,⟨geom,tr⟩,near⟩ := ((sphere_of_unknot E C loc ci).and (left.and (model.and
    (((safe.and C.smoothingCircles_trace).filter_mono nhdsWithin_le_nhds).and
    (physical_crossing_of_spanning_sphere C fan))))).exists
  have emb := (C.box s).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model ms))
  obtain ⟨sphere⟩ := supply hs (E.before s hs) emb (fun e => (tr.1 e).1)
    (by simpa only [(tr.1 false).2,(tr.1 true).2] using! geom.2.2 hs.2.ne)
    ⟨Q,r,rp,by simpa only [(tr.1 true).2] using! geom.1,by simpa only [(tr.1 false).2] using! geom.2.1⟩
  obtain ⟨u,hu,move⟩ := (right.and near).exists
  exact E.after u hu ((move sphere).symm.trans (E.before s hs))

theorem FocalInteriorGeometry.trefoil_of_split_unknot_band_sphere
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (knotted : ¬IsUnknot (range K.curve)) (selected : Chunk9.Selected K a t c)
    {ρ : ℝ} (pos : 0<ρ)
    (sphere_of_unknot : ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E → C.i=c → ∀ s∈Ioo E.p E.b, IsUnknot (E.D.family s) →
      Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
      (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
      bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
      SphereSeparated (range (C.smoothingCircle s true)) (range (C.smoothingCircle s false)) →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) :
    HasTrefoilHexagon K := by
  apply D.trefoil_of_split_unknot_band_sphere_near knotted selected pos
  intro E C loc ci
  exact Filter.Eventually.of_forall (fun s => sphere_of_unknot E C loc ci s)

end
end Trefoil.FocusCases
