import TrexagonCompat
import Trefoil.SplitBandRibbon
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace Trefoil.SplitBand
open Set Filter Metric Topology
open scoped Topology

theorem regular_levels_on_strip (f : ℝ × ℝ → ℝ) (cf : Continuous f)
    {lo hi s : ℝ} (hs : s ∈ Ioo lo hi)
    (only : ∀ y ∈ Icc lo hi, f (0,y) = 0 ↔ y = s)
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (df : HasStrictFDerivAt f D (0,s))
    (transverse : D (0,1) ≠ 0) :
    ∃ g : ℝ × ℝ → ℝ, g (0,0)=s ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), ContinuousAt g q ∧ g q ∈ Ioo lo hi ∧
        ∀ y ∈ Icc lo hi, f (q.1,y)=q.2 ↔ y=g q := by
  let G (p : ℝ × ℝ) := (p.1, f p)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have dG : HasStrictFDerivAt G L (0,s) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk df
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : v.1 = 0 := congrArg Prod.fst h
    have h₂ : D v = 0 := congrArg Prod.snd h
    have repr : v = v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp [h₁]
    rw [repr,map_smul] at h₂
    exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right transverse)
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt G iso.toContinuousLinearMap (0,s) := dG
  let e := strict.toOpenPartialHomeomorph G
  have src : (0,s) ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have center : G (0,s) = (0,0) := Prod.ext rfl ((only s (Ioo_subset_Icc_self hs)).mpr rfl)
  have tgt : ((0:ℝ),(0:ℝ)) ∈ e.target := center ▸ e.map_source src
  let g (q : ℝ × ℝ) := (e.symm q).2
  have at0 : g (0,0)=s := congrArg Prod.snd (show e.symm (0,0)=(0,s) by rw [←center]; exact e.left_inv src)
  have cg (q) (hq : q∈e.target) : ContinuousAt g q := continuous_snd.continuousAt.comp (e.symm.continuousAt hq)
  have reindex : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have localize : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), ∀ y ∈ Icc lo hi, f (q.1,y)=q.2 → (q.1,y)∈e.source := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    by_cases eq : y=s
    · subst y
      exact (reindex.continuousAt.eventually (e.open_source.mem_nhds src)).mono (fun _ m _ => m)
    · have n : f (0,y)≠0 := mt (only y hy).mp eq
      have openNe := isOpen_ne_fun (cf.comp reindex) (continuous_snd.comp continuous_fst)
      have away : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),y), f (p.1.1,p.2) ≠ p.1.2 :=
        openNe.mem_nhds (x := ((0,0),y)) n
      exact away.mono (fun _ ne m => (ne m).elim)
  refine ⟨g,at0,?_⟩
  filter_upwards [e.open_target.mem_nhds tgt,localize,
    (cg _ tgt).eventually (isOpen_Ioo.mem_nhds (at0 ▸ hs : g (0,0) ∈ Ioo lo hi))] with q hq safe interior
  have inv : G (e.symm q)=q := e.right_inv hq
  have first := congrArg (fun p : ℝ × ℝ => p.1) inv
  have both : e.symm q=(q.1,g q) := Prod.ext first rfl
  refine ⟨cg q hq,interior,fun y hy => ⟨?_,?_⟩⟩
  · intro hit
    have eq : G (q.1,y)=q := Prod.ext rfl hit
    exact congrArg Prod.snd (show (q.1,y)=e.symm q by rw [←eq]; exact (e.left_inv (safe y hy hit)).symm)
  · rintro rfl
    have hit : f (e.symm q)=q.2 := congrArg Prod.snd inv
    rwa [both] at hit

private theorem unique_level_on_thin_strip (f : ℝ × ℝ → ℝ) (cf : Continuous f)
    {lo hi s : ℝ} (hs : s ∈ Ioo lo hi)
    (only : ∀ y ∈ Icc lo hi, f (0,y) = 0 ↔ y = s)
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (df : HasStrictFDerivAt f D (0,s))
    (transverse : D (0,1) ≠ 0) :
    ∃ g : ℝ → ℝ, g 0 = s ∧ ContinuousAt g 0 ∧
      (∀ᶠ w in 𝓝 (0:ℝ), ContinuousAt g w ∧ g w ∈ Ioo lo hi ∧
        ∀ y ∈ Icc lo hi, f (w,y) = 0 ↔ y = g w) := by
  obtain ⟨g,at0,near⟩ := regular_levels_on_strip f cf hs only df transverse
  let line (w : ℝ) := (w,(0:ℝ))
  have c : Continuous line := continuous_id.prodMk continuous_const
  refine ⟨g ∘ line,at0,near.self_of_nhds.1.comp (f := line) (c.continuousAt (x:=0)),?_⟩
  filter_upwards [(c.continuousAt (x:=0)) near] with w good
  exact ⟨good.1.comp (f := line) c.continuousAt,good.2⟩

theorem spanning_arc_on_thin_band (B : ℝ × ℝ → Space) (cont : Continuous B)
    {r w₀ lo hi s : ℝ} (rp : 0 < r) (wp : 0 < w₀) (hs : s ∈ Ioo lo hi)
    (embedded : InjOn B (Icc (-w₀) w₀ ×ˢ Icc lo hi))
    (core : ∀ y ∈ Icc lo hi, B (0,y) ∈ sphere 0 r ↔ y = s)
    {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (der : HasStrictFDerivAt (fun p => ‖B p‖^2 - r^2) D (0,s))
    (transverse : D (0,1) ≠ 0) :
    ∃ d ∈ Ioc (0:ℝ) w₀, ∃ g : ℝ → ℝ, g 0 = s ∧
      (∀ w ∈ Icc (-d) d, g w ∈ Ioo lo hi) ∧
      IsEmbedding (fun w : Icc (-d) d => B (w.val,g w.val)) ∧
      sphere 0 r ∩ B '' (Icc (-d) d ×ˢ Icc lo hi) =
        range (fun w : Icc (-d) d => B (w.val,g w.val)) := by
  let f (p : ℝ × ℝ) := ‖B p‖^2 - r^2
  have level (p : ℝ × ℝ) : f p = 0 ↔ B p ∈ sphere 0 r := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [f]
    constructor
    · intro h; nlinarith [norm_nonneg (B p)]
    · intro h; rw [h,sub_self]
  obtain ⟨g,g0,_,near⟩ := unique_level_on_thin_strip f ((cont.norm.pow 2).sub continuous_const)
    hs (fun y hy => (level _).trans (core y hy)) der transverse
  obtain ⟨η,ηp,ok⟩ := Metric.mem_nhds_iff.mp near
  let d := min w₀ (η/2)
  have dp : 0 < d := lt_min wp (half_pos ηp)
  have dw : d ≤ w₀ := min_le_left ..
  have narrow {w : ℝ} (hw : w ∈ Icc (-d) d) : w ∈ ball (0:ℝ) η := by
    rw [Real.ball_eq_Ioo]
    have bound := min_le_right w₀ (η/2)
    change -d ≤ w ∧ w ≤ d at hw
    dsimp [d] at hw
    constructor <;> linarith [hw.1,hw.2]
  have longitudinal (w) (hw : w ∈ Icc (-d) d) := (ok (narrow hw)).2.1
  have graphMem (w : Icc (-d) d) : (w.val,g w.val) ∈ Icc (-w₀) w₀ ×ˢ Icc lo hi :=
    ⟨⟨(neg_le_neg dw).trans w.property.1,w.property.2.trans dw⟩,Ioo_subset_Icc_self (longitudinal w w.property)⟩
  let arc (w : Icc (-d) d) := B (w.val,g w.val)
  have c : Continuous arc := by
    apply cont.comp (continuous_subtype_val.prodMk _)
    exact continuous_iff_continuousAt.mpr (fun w =>
      (ok (narrow w.property)).1.comp continuous_subtype_val.continuousAt)
  have inj : Function.Injective arc := fun w v h =>
    Subtype.ext (congrArg Prod.fst (embedded (graphMem w) (graphMem v) h))
  refine ⟨d,⟨dp,dw⟩,g,g0,longitudinal,(c.isClosedEmbedding inj).isEmbedding,?_⟩
  ext x
  constructor
  · rintro ⟨on,⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩⟩
    have eq := ((ok (narrow hw)).2.2 y hy).mp ((level _).mpr on)
    exact ⟨⟨w,hw⟩,by rw [eq]⟩
  · rintro ⟨w,rfl⟩
    have hy := Ioo_subset_Icc_self (longitudinal w w.property)
    exact ⟨(level _).mp (((ok (narrow w.property)).2.2 _ hy).mpr rfl),
      ⟨(w.val,g w.val),⟨w.property,hy⟩,rfl⟩⟩

end Trefoil.SplitBand
