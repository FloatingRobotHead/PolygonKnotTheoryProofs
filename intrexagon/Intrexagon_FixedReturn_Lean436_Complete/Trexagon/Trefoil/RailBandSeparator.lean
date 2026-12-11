import TrexagonCompat
import Trefoil.CommonSurgery
import Trefoil.RoundRailGeometry

namespace Trefoil.Tangle
open Set Filter Metric Topology SplitBand
open scoped Topology
noncomputable section

open private unique_level_on_thin_strip from Trefoil.ThinBandSpanningArc
open private sphere_width_mask from Trefoil.RegularRailSphere
open private shrink_crossing_disks from Trefoil.LocalProductCrossing
open private nonvanishing_strand from CrossingBands

theorem band_sphere_of_single_rail (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖)
    {k c r : ℝ} (nk : k≠0) (small : |k|<1/4) (hc : c∈Ioo (0:ℝ) 1)
    (W : Space ≃ₜ Space) (rp : 0<r)
    (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) (railClosure D O k), ‖W x‖≠r)
    (one : ∀ z : Time, ‖W (D (z.val,0))‖=r ↔ z.val=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D p)‖) L (c,0))
    (trans : L (1,0)≠0) :
    ∃ P : TransverseBandSphere D k (railClosure D O k), P.radius=r ∧
      EqOn P.chart W (bandSmoothing (D ∘ chordBand k) (railClosure D O k)) ∧
      (P.spanning.arc 0).1.val=c := by
  let F := D.trans W
  let v (s : ℝ) := Complex.equivRealProdCLM.symm ((1-2*s)/2,k*(1-(1-2*s)^2))
  have sv : ContDiff ℝ 1 v := by
    apply Complex.equivRealProdCLM.symm.contDiff.comp
    simp only [div_eq_mul_inv]
    fun_prop
  let material (p : ℝ × ℝ) : ℝ × ℂ := (p.2,p.1 • v p.2)
  have sm : ContDiff ℝ 1 material := contDiff_snd.prodMk (contDiff_fst.smul (sv.comp contDiff_snd))
  let f (p : ℝ × ℝ) := ‖F (material p)‖-r
  have cf : Continuous f := (F.continuous.comp sm.continuous).norm.sub continuous_const
  have axis (s : ℝ) : material (0,s)=(s,0) := by simp [material]
  have md := sm.contDiffAt.hasStrictFDerivAt_fderiv (x:=(0,c)) (by norm_num)
  have along : HasDerivAt (fun s : ℝ => ((0:ℝ),s)) (0,1) c :=
    (hasDerivAt_const c (0:ℝ)).prodMk (hasDerivAt_id c)
  have identityPath : HasDerivAt (fun s : ℝ => material (0,s)) (1,0) c := by
    simp_rw [axis]; exact (hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℂ))
  have column := (md.hasFDerivAt.comp_hasDerivAt c along).unique identityPath
  have dl : HasStrictFDerivAt (fun p => ‖F p‖) L (material (0,c)) := by rw [axis]; exact der
  have df := (dl.comp (0,c) md).sub_const r
  obtain ⟨g,g0,_,strip⟩ := unique_level_on_thin_strip f cf hc
    (fun s hs => by simpa [f,axis,sub_eq_zero] using! one ⟨s,hs⟩) df
    (show L ((fderiv ℝ material (0,c)) (0,1))≠0 by rwa [column])
  obtain ⟨η,ηp,graph⟩ := Metric.mem_nhds_iff.mp strip
  let d := min 1 (η/2)
  have dp : 0<d := lt_min one_pos (half_pos ηp)
  have d1 : d≤1 := min_le_left ..
  have thin (u : Time) : d*u.val∈ball (0:ℝ) η := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg dp.le u.property.1)]
    exact (mul_le_of_le_one_right dp.le u.property.2).trans_lt ((min_le_right ..).trans_lt (half_lt_self ηp))
  obtain ⟨mask,bounds,ends,near,hit⟩ := sphere_width_mask F (k:=k) hc
    (fun z hz u => clear _ (.inr ⟨(z,u),hz,rfl⟩))
  let width : C(ℝ,ℝ) := ⟨fun s => mask s+(1-mask s)*d,by fun_prop⟩
  have size (s : ℝ) : width s∈Ioc (0:ℝ) 1 := by
    have ⟨lo,hi⟩ := bounds s
    change 0 < mask s+(1-mask s)*d ∧ mask s+(1-mask s)*d ≤ 1
    constructor
    · nlinarith [mul_nonneg lo (sub_nonneg.mpr d1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr d1)]
  obtain ⟨H,_,_,_,fix,scale⟩ := shrink_crossing_disks nk small width size
    (fun s out => by simp [width,ends s out])
  let h := H 1
  let W' := D.symm.trans (h.trans F)
  have coord (p) : W' (D p)=F (h p) := congrArg (fun x => F (h x)) (D.symm_apply_apply p)
  have same : EqOn W' W (bandSmoothing (D ∘ chordBand k) (railClosure D O k)) := by
    rw [surgery_on_fixed_exterior D O outside small]
    rintro _ (⟨p,hp,rfl⟩|⟨⟨z,u⟩,hz,rfl⟩)
    · rw [coord,show h p=p from fix 1 _ _ (outside p hp)]; rfl
    · change W' (D (chordBand 0 (z,u)))=_
      rw [coord]
      change F (H 1 (z.val,_))=_
      rw [fix]
      · rfl
      · rcases (show z=0 ∨ z=1 from hz) with rfl|rfl
        · exact .inl le_rfl
        · exact .inr (.inl le_rfl)
  have act (z u : Time) : h (chordBand k (z,u))=material (width z.val*u.val,z.val) := by
    have bounded : ‖(u.val:ℂ)*crossingStrand k z‖≤‖crossingStrand k z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) u.property.2
    rw [show h (chordBand k (z,u))=_ from scale z _ bounded]
    refine Prod.ext rfl ?_
    change (width z.val:ℂ)*((u.val:ℂ)*v z.val)=((width z.val*u.val):ℝ) • v z.val
    simp [Complex.real_smul,mul_assoc]
  have control (z u : Time) {b : ℝ} (hb : b∈Ioc (0:ℝ) 1) (level : f (b*u.val,z.val)=0) :
      width z.val=d := by
    let t : Time := ⟨b*u.val,mul_nonneg hb.1.le u.property.1,
      mul_le_one₀ hb.2 u.property.1 u.property.2⟩
    have inner : ‖F (chordBand k (z,t))‖=r := sub_eq_zero.mp level
    simp [width,hit z t inner]
  let longitudinal (u : Time) : Time := ⟨g (d*u.val),Ioo_subset_Icc_self (graph (thin u)).2.1⟩
  have hit_iff (z u : Time) : W' (D (chordBand k (z,u)))∈sphere 0 r ↔ z=longitudinal u := by
    rw [coord,act,mem_sphere_zero_iff_norm,←sub_eq_zero,Subtype.ext_iff]
    change f (width z.val*u.val,z.val)=0 ↔ z.val=g (d*u.val)
    have root := (graph (thin u)).2.2 z.val z.property
    constructor
    · intro atLevel
      exact root.mp (control z u (size _) atLevel ▸ atLevel)
    · intro eq
      have atLevel := root.mpr eq
      rwa [control z u ⟨dp,d1⟩ atLevel]
  let arc : C(Time,Time × Time) := ⟨fun u => (longitudinal u,u),by
    apply Continuous.prodMk _ continuous_id
    apply Continuous.subtype_mk
    change Continuous (fun u : Time => g (d*u.val))
    exact continuous_iff_continuousAt.mpr (fun u => (graph (thin u)).1.comp (f:=fun t : Time => d*t.val)
      (continuous_const.mul continuous_subtype_val).continuousAt)⟩
  have arc0 : (arc 0).1.val=c := by simpa [arc,longitudinal] using! g0
  let span : SpanningBandIntersection (D.trans W') k r :=
    { arc := arc
      embedding := (arc.continuous.isClosedEmbedding (fun a b eq => congrArg Prod.snd eq)).isEmbedding
      start := rfl
      finish := rfl
      interior := fun u h₀ h₁ => ⟨lt_of_le_of_ne u.property.1 (fun eq => h₀ (Subtype.ext eq.symm)),
        lt_of_le_of_ne u.property.2 (fun eq => h₁ (Subtype.ext eq))⟩
      intersection := by
        ext x
        constructor
        · rintro ⟨on,⟨⟨z,u⟩,rfl⟩⟩
          obtain rfl := (hit_iff z u).mp on
          exact ⟨u,rfl⟩
        · rintro ⟨u,rfl⟩
          exact ⟨(hit_iff _ u).mpr rfl,⟨arc u,rfl⟩⟩ }
  let T := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (d • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have fixes (s : ℝ) : T (s,0)=(s,0) := by simp [T]
  have nearRail : ∀ᶠ p : ℝ × ℂ in 𝓝 (c,0), h p=T p := by
    have positive : ‖(0:ℂ)‖<‖v c‖ := by
      rw [norm_zero]; exact norm_pos_iff.mpr (nonvanishing_strand nk ⟨c,Ioo_subset_Icc_self hc⟩)
    have tube := (isOpen_lt continuous_snd.norm (sv.continuous.comp continuous_fst).norm).mem_nhds (x:=(c,(0:ℂ))) positive
    have cut := (continuous_fst.continuousAt (x:=(c,(0:ℂ)))).eventually (near.and (isOpen_Ioo.mem_nhds hc))
    filter_upwards [tube,cut] with p ht hs
    have act' := scale ⟨p.1,Ioo_subset_Icc_self hs.2⟩ p.2 (le_of_lt ht)
    simpa [h,T,width,hs.1,Complex.real_smul] using! act'
  have before : HasStrictFDerivAt (fun p => ‖F p‖) L (T (c,0)) := by rw [fixes]; exact der
  have after : HasStrictFDerivAt (fun p => ‖W' (D p)‖) (L.comp T) (c,0) :=
    (before.comp (c,0) T.hasStrictFDerivAt).congr_of_eventuallyEq
      (nearRail.mono (fun p eq => by change ‖F (T p)‖=‖W' (D p)‖; rw [coord,eq]))
  let P : TransverseBandSphere D k (railClosure D O k) :=
    { chart := W', radius := r, pos := rp, misses := fun x hx => by rw [same hx]; exact clear x hx
      spanning := span, derivative := L.comp T, regular := arc0.symm ▸ after
      transverse := by change L (T (1,0))≠0; rwa [fixes] }
  exact ⟨P,rfl,same,arc0⟩

theorem band_sphere_iff_single_rail (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {k : ℝ} (nk : k≠0) (small : |k|<1/4) :
    Nonempty (TransverseBandSphere D k (railClosure D O k)) ↔
      ∃ (W : Space ≃ₜ Space) (r c : ℝ) (L : (ℝ × ℂ) →L[ℝ] ℝ), 0<r ∧ c∈Ioo (0:ℝ) 1 ∧
        (∀ x∈bandSmoothing (D ∘ chordBand k) (railClosure D O k), ‖W x‖≠r) ∧
        (∀ z : Time, ‖W (D (z.val,0))‖=r ↔ z.val=c) ∧
        HasStrictFDerivAt (fun p => ‖W (D p)‖) L (c,0) ∧ L (1,0)≠0 := by
  constructor
  · rintro ⟨P⟩
    let a := (P.spanning.arc 0).1
    have only (z : Time) : ‖P.chart (D (z.val,0))‖=P.radius ↔ z=a := by
      simpa [a,boundaryRail,chordBand,mem_sphere_zero_iff_norm] using! P.spanning.rail_hits nk z false
    have noEnd (hz : a=0 ∨ a=1) : False := by
      have miss := P.misses _ (Or.inr ⟨(a,0),hz,rfl⟩)
      exact miss (by simpa [chordBand] using! (only a).mpr rfl)
    have interior : a.val∈Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne a.property.1 (fun eq => noEnd (.inl (Subtype.ext eq.symm))),
        lt_of_le_of_ne a.property.2 (fun eq => noEnd (.inr (Subtype.ext eq)))⟩
    exact ⟨P.chart,P.radius,a.val,P.derivative,P.pos,interior,P.misses,
      fun z => (only z).trans Subtype.ext_iff,P.regular,P.transverse⟩
  · rintro ⟨W,r,c,L,rp,hc,clear,one,der,trans⟩
    obtain ⟨P,_⟩ := band_sphere_of_single_rail D O outside nk small hc W rp clear one der trans
    exact ⟨P⟩

theorem band_sphere_of_round_separation (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {k : ℝ} (nk : k≠0) (small : |k|<1/4)
    (V : (ℝ × ℂ) ≃L[ℝ] Space) (o : Space) {r : ℝ} (rp : 0<r)
    (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) (railClosure D O k), ‖V (D.symm x)-o‖≠r)
    (sides : (‖V (0,0)-o‖<r ∧ r<‖V (1,0)-o‖) ∨ (r<‖V (0,0)-o‖ ∧ ‖V (1,0)-o‖<r)) :
    ∃ P : TransverseBandSphere D k (railClosure D O k), P.radius=r ∧
      ∀ x∈bandSmoothing (D ∘ chordBand k) (railClosure D O k), P.chart x=V (D.symm x)-o := by
  obtain ⟨c,hc,one,L,der,trans⟩ := round_sphere_on_affine_rail V o rp sides
  let W := D.symm.trans (V.toHomeomorph.trans (Homeomorph.subRight o))
  have eq (p : ℝ × ℂ) : W (D p)=V p-o := congrArg (fun q => V q-o) (D.symm_apply_apply p)
  obtain ⟨P,same,keep,_⟩ := band_sphere_of_single_rail D O outside nk small hc W rp clear
    (fun z => by rw [eq]; exact one z) (by simpa only [eq] using! der) trans
  exact ⟨P,same,keep⟩

end
end Trefoil.Tangle
