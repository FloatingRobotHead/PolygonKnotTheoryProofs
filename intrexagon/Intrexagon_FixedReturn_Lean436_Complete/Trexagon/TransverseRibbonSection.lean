import TrexagonCompat
import PrivateSphereAtMark
import RegularParameterizedInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section

theorem continuous_monotone_root
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : X → ℝ → ℝ) {l r : ℝ} (lr : l<r)
    (joint : Continuous (fun p : X × Icc l r => f p.1 p.2))
    (mono : ∀ x, StrictMonoOn (f x) (Icc l r))
    (bracket : ∀ x, f x l<0 ∧ 0<f x r) :
    ∃ root : X → Icc l r, Continuous root ∧
      (∀ x, f x (root x)=0) ∧
      (∀ x, l<(root x).val ∧ (root x).val<r) := by
  have hl : l∈Icc l r := left_mem_Icc.mpr lr.le
  have hr : r∈Icc l r := right_mem_Icc.mpr lr.le
  have gap (x : X) : 0<f x r-f x l := by linarith [(bracket x).1,(bracket x).2]
  obtain ⟨parameter,cp,_,equation,_⟩ :=
    Cone.parameterized_interval_inverse f lr joint mono
  let time (x : X) : Time := ⟨-f x l/(f x r-f x l),
    div_nonneg (neg_nonneg.mpr (bracket x).1.le) (gap x).le,
    (div_le_one (gap x)).mpr (by linarith [(bracket x).2])⟩
  have cl : Continuous (fun x : X => f x l) :=
    joint.comp (continuous_id.prodMk (continuous_const (y:=(⟨l,hl⟩ : Icc l r))))
  have cr : Continuous (fun x : X => f x r) :=
    joint.comp (continuous_id.prodMk (continuous_const (y:=(⟨r,hr⟩ : Icc l r))))
  have ct : Continuous time :=
    (cl.neg.div (cr.sub cl) (fun x => (gap x).ne')).subtype_mk _
  let root (x : X) := parameter (x,time x)
  have zero (x : X) : f x (root x)=0 := by
    rw [show root x=parameter (x,time x) from rfl,equation]
    change f x l+(f x r-f x l)*(-f x l/(f x r-f x l))=0
    field_simp [(gap x).ne'] <;> ring
  refine ⟨root,cp.comp (continuous_id.prodMk ct),zero,?_⟩
  intro x
  constructor
  · apply lt_of_le_of_ne (root x).property.1
    intro eq
    have e := zero x
    rw [←eq] at e
    exact (bracket x).1.ne e
  · apply lt_of_le_of_ne (root x).property.2
    intro eq
    have e := zero x
    rw [eq] at e
    exact (bracket x).2.ne' e

theorem transverse_zero_spanning_graph
    (f df : ℝ × ℝ → ℝ) (continuousF : Continuous f) {s₀ : ℝ}
    (interior : s₀∈Ioo (0:ℝ) 1)
    (onlyZero : ∀ s∈Icc (0:ℝ) 1, f (s,1)=0 ↔ s=s₀)
    (continuousD : ContinuousAt df (s₀,1)) (positive : 0<df (s₀,1))
    (derivative : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀,1),
      HasDerivAt (fun s => f (s,p.2)) (df p) p.1) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          f (s,u.val)=0 ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ := by
  have atZero : f (s₀,1)=0 := (onlyZero s₀ (Ioo_subset_Icc_self interior)).mpr rfl
  have positiveNear : ∀ᶠ p in 𝓝 (s₀,1), 0<df p :=
    continuousD.eventually (Ioi_mem_nhds positive)
  obtain ⟨δ,δpos,nearData⟩ := Metric.mem_nhds_iff.mp (derivative.and positiveNear)
  let h := min δ (min s₀ (1-s₀))/2
  have hpos : 0<h := half_pos (lt_min δpos (lt_min interior.1 (sub_pos.mpr interior.2)))
  have hδ : h<δ := (half_lt_self (lt_min δpos
    (lt_min interior.1 (sub_pos.mpr interior.2)))).trans_le (min_le_left ..)
  have hs : h<s₀ := (half_lt_self (lt_min δpos
    (lt_min interior.1 (sub_pos.mpr interior.2)))).trans_le
      ((min_le_right ..).trans (min_le_left ..))
  have he : h<1-s₀ := (half_lt_self (lt_min δpos
    (lt_min interior.1 (sub_pos.mpr interior.2)))).trans_le
      ((min_le_right ..).trans (min_le_right ..))
  let l := s₀-h
  let r := s₀+h
  have order : 0<l ∧ l<s₀ ∧ s₀<r ∧ r<1 := by
    dsimp [l,r]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have lr : l<r := order.2.1.trans order.2.2.1
  have region {s u : ℝ} (ss : s∈Icc l r) (uu : dist u 1<h) :
      (s,u)∈ball (s₀,1) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,uu.trans hδ⟩
    rw [Real.dist_eq,abs_lt]
    dsimp [l,r] at ss
    constructor <;> linarith [ss.1,ss.2]
  have mono {u : ℝ} (uu : dist u 1<h) :
      StrictMonoOn (fun s => f (s,u)) (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      ((continuousF.comp (continuous_id.prodMk continuous_const)).continuousOn)
    intro s ss
    obtain ⟨hd,hp⟩ := nearData (region (interior_subset ss) uu)
    change 0<deriv (fun s => f (s,u)) s
    rw [hd.deriv]
    exact hp
  have atOneNear : dist (1:ℝ) 1<h := by simpa using! hpos
  have atLeft : f (l,1)<0 := by
    rw [←atZero]
    exact mono atOneNear (left_mem_Icc.mpr lr.le)
      ⟨order.2.1.le,order.2.2.1.le⟩ order.2.1
  have atRight : 0<f (r,1) := by
    rw [←atZero]
    exact mono atOneNear ⟨order.2.1.le,order.2.2.1.le⟩
      (right_mem_Icc.mpr lr.le) order.2.2.1
  have leftNear : ∀ᶠ u in 𝓝 (1:ℝ), f (l,u)<0 :=
    (continuousF.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
      (Iio_mem_nhds atLeft)
  have rightNear : ∀ᶠ u in 𝓝 (1:ℝ), 0<f (r,u) :=
    (continuousF.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
      (Ioi_mem_nhds atRight)
  let E := Icc (0:ℝ) l ∪ Icc r 1
  have compactE : IsCompact E := isCompact_Icc.union isCompact_Icc
  have noZeroNear : ∀ᶠ u in 𝓝 (1:ℝ), ∀ s∈E, f (s,u)≠0 := by
    apply compactE.eventually_forall_of_forall_eventually
    intro s ss
    have sin : s∈Icc (0:ℝ) 1 := by
      rcases ss with left|right
      · exact ⟨left.1,left.2.trans order.2.1.le |>.trans interior.2.le⟩
      · exact ⟨order.1.le.trans (order.2.1.le.trans (order.2.2.1.le.trans right.1)),right.2⟩
    have sn : s≠s₀ := by
      intro eq
      subst s
      rcases ss with left|right
      · exact (not_le_of_gt order.2.1) left.2
      · exact (not_le_of_gt order.2.2.1) right.1
    have fn : f (s,1)≠0 := fun eq => sn ((onlyZero s sin).mp eq)
    have co : ContinuousAt (fun p : ℝ × ℝ => f (p.2,p.1)) (1,s) :=
      (continuousF.comp continuous_swap).continuousAt
    exact co.eventually (show {y : ℝ | y≠0}∈𝓝 (f (s,1)) from
      isClosed_singleton.isOpen_compl.mem_nhds fn)
  have near : ∀ᶠ u in 𝓝 (1:ℝ), dist u 1<h ∧ f (l,u)<0 ∧
      0<f (r,u) ∧ ∀ s∈E, f (s,u)≠0 :=
    (show ∀ᶠ u in 𝓝 (1:ℝ), dist u 1<h from ball_mem_nhds (1:ℝ) hpos).and
      (leftNear.and (rightNear.and noZeroNear))
  obtain ⟨ρ,ρpos,good⟩ := Metric.mem_nhds_iff.mp near
  let ε := min ρ 1/2
  have εpos : 0<ε := half_pos (lt_min ρpos zero_lt_one)
  have ερ : ε<ρ := (half_lt_self (lt_min ρpos zero_lt_one)).trans_le (min_le_left ..)
  have εone : ε<1 := (half_lt_self (lt_min ρpos zero_lt_one)).trans_le (min_le_right ..)
  have inside (u : Icc (1-ε) 1) : u.val∈ball (1:ℝ) ρ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [u.property.1,u.property.2]
  obtain ⟨root,continuousRoot,rootZero,rootInterior⟩ := continuous_monotone_root
    (fun (u : Icc (1-ε) 1) s => f (s,u.val)) lr
    (continuousF.comp (continuous_subtype_val.comp continuous_snd |>.prodMk
      (continuous_subtype_val.comp continuous_fst)))
    (fun u => mono (good (inside u)).1)
    (fun u => ⟨(good (inside u)).2.1,(good (inside u)).2.2.1⟩)
  let root' (u : Icc (1-ε) 1) : Ioo (0:ℝ) 1 := ⟨root u,
    order.1.trans (rootInterior u).1,(rootInterior u).2.trans order.2.2.2⟩
  have exactRoot (u : Icc (1-ε) 1) (s : ℝ) (ss : s∈Icc (0:ℝ) 1) :
      f (s,u.val)=0 ↔ s=(root' u).val := by
    constructor
    · intro eq
      have middle : s∈Icc l r := by
        constructor
        · by_cases sl : l≤s
          · exact sl
          · exact False.elim ((good (inside u)).2.2.2 s
              (Or.inl ⟨ss.1,(not_le.mp sl).le⟩) eq)
        · by_cases sr : s≤r
          · exact sr
          · exact False.elim ((good (inside u)).2.2.2 s
              (Or.inr ⟨(not_le.mp sr).le,ss.2⟩) eq)
      exact (mono (good (inside u)).1).injOn middle (root u).property
        (eq.trans (rootZero u).symm)
    · intro eq
      rw [eq]
      exact rootZero u
  refine ⟨ε,⟨εpos,εone⟩,root',
    (continuous_subtype_val.comp continuousRoot).subtype_mk _,exactRoot,?_⟩
  exact ((exactRoot ⟨1,by constructor <;> linarith⟩ s₀
    (Ioo_subset_Icc_self interior)).mp atZero).symm

theorem transverse_zero_spanning_graph_of_nonzero
    (f df : ℝ × ℝ → ℝ) (continuousF : Continuous f) {s₀ : ℝ}
    (interior : s₀∈Ioo (0:ℝ) 1)
    (onlyZero : ∀ s∈Icc (0:ℝ) 1, f (s,1)=0 ↔ s=s₀)
    (continuousD : ContinuousAt df (s₀,1)) (nonzero : df (s₀,1)≠0)
    (derivative : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀,1),
      HasDerivAt (fun s => f (s,p.2)) (df p) p.1) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          f (s,u.val)=0 ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · obtain ⟨ε,hε,root,co,exactRoot,last⟩ := transverse_zero_spanning_graph
      (fun p => -f p) (fun p => -df p) continuousF.neg interior
      (fun s hs => by simpa only [neg_eq_zero] using! onlyZero s hs)
      continuousD.neg (neg_pos.mpr negative) (derivative.mono fun p hp => hp.neg)
    exact ⟨ε,hε,root,co,fun u s hs => by simpa only [neg_eq_zero] using! exactRoot u s hs,last⟩
  · exact transverse_zero_spanning_graph f df continuousF interior onlyZero
      continuousD positive derivative

theorem narrow_ribbon_sphere_section_of_transverse_tangent
    (B : ℝ × ℝ → Space) (smooth : ContDiff ℝ 1 B)
    (G : Space ≃ₜ Space) {R δ s₀ : ℝ} {V W : Space}
    (radiusPositive : 0<R) (patchPositive : 0<δ)
    (interior : s₀∈Ioo (0:ℝ) 1) (transverse : ⟪W,V⟫_ℝ≠0)
    (tangent : HasDerivAt (fun s => B (s,1)) V s₀)
    (single : ∀ s∈Icc (0:ℝ) 1, G (B (s,1))∈sphere (0:Space) R ↔ s=s₀)
    (round : ∀ y∈ball (B (s₀,1)) δ, G y=y-B (s₀,1)+W) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          G (B (s,u.val))∈sphere (0:Space) R ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ := by
  let D (p : ℝ × ℝ) := fderiv ℝ B p (1,0)
  have continuousD : Continuous D := by
    have ht : Continuous (fun p : ℝ × ℝ => (p,((1,0) : ℝ × ℝ))) :=
      continuous_id.prodMk continuous_const
    have hc := (smooth.continuous_fderiv_apply (by norm_num)).comp ht
    exact hc
  have derivativeB (s u : ℝ) : HasDerivAt (fun z => B (z,u)) (D (s,u)) s := by
    exact ((smooth.differentiable (by norm_num)) (s,u)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))
  have atTangent : D (s₀,1)=V := (derivativeB s₀ 1).unique tangent
  let f (p : ℝ × ℝ) := ‖G (B p)‖^2-R^2
  let df (p : ℝ × ℝ) := 2*⟪B p-B (s₀,1)+W,D p⟫_ℝ
  have continuousF : Continuous f :=
    ((G.continuous.comp smooth.continuous).norm.pow 2).sub continuous_const
  have continuousDf : Continuous df := by
    have cvalue : Continuous (fun p : ℝ × ℝ => B p-B (s₀,1)+W) :=
      (smooth.continuous.sub continuous_const).add continuous_const
    change Continuous (fun p : ℝ × ℝ => 2*⟪B p-B (s₀,1)+W,D p⟫_ℝ)
    exact continuous_const.mul (cvalue.inner continuousD)
  have sphereZero (p : ℝ × ℝ) : f p=0 ↔ G (B p)∈sphere (0:Space) R := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [f]
    constructor
    · intro eq
      nlinarith [norm_nonneg (G (B p))]
    · intro eq
      rw [eq]
      ring
  have nonzeroDf : df (s₀,1)≠0 := by
    change 2*⟪B (s₀,1)-B (s₀,1)+W,D (s₀,1)⟫_ℝ≠0
    rw [atTangent,sub_self,zero_add]
    exact mul_ne_zero (by norm_num) transverse
  have inPatch : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀,1), B p∈ball (B (s₀,1)) δ :=
    smooth.continuous.continuousAt.eventually (ball_mem_nhds _ patchPositive)
  have derivativeF : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀,1),
      HasDerivAt (fun s => f (s,p.2)) (df p) p.1 := by
    filter_upwards [inPatch] with p hp
    have substitute : ∀ᶠ s in 𝓝 p.1, G (B (s,p.2))=B (s,p.2)-B (s₀,1)+W := by
      have near : ∀ᶠ s in 𝓝 p.1, B (s,p.2)∈ball (B (s₀,1)) δ :=
        (smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
          (isOpen_ball.mem_nhds hp)
      exact near.mono (fun s hs => round _ hs)
    have hd := (((derivativeB p.1 p.2).sub_const (B (s₀,1))).add_const (W)).norm_sq.sub_const (R^2)
    apply hd.congr_of_eventuallyEq
    exact substitute.mono (fun s hs => by dsimp [f]; rw [hs])
  obtain ⟨ε,hε,root,co,exactRoot,upper⟩ := transverse_zero_spanning_graph_of_nonzero f df continuousF
    interior (fun s hs => (sphereZero (s,1)).trans (single s hs))
    continuousDf.continuousAt nonzeroDf derivativeF
  refine ⟨ε,hε,root,co,?_,upper⟩
  intro u s hs
  exact (sphereZero (s,u.val)).symm.trans (exactRoot u s hs)

theorem narrow_ribbon_sphere_section_of_nonzero_tangent
    (B : ℝ × ℝ → Space) (smooth : ContDiff ℝ 1 B)
    (G : Space ≃ₜ Space) {R κ δ s₀ : ℝ} {V : Space}
    (radiusPositive : 0<R) (normalNonzero : κ≠0) (patchPositive : 0<δ)
    (interior : s₀∈Ioo (0:ℝ) 1) (nonzero : V≠0)
    (tangent : HasDerivAt (fun s => B (s,1)) V s₀)
    (single : ∀ s∈Icc (0:ℝ) 1, G (B (s,1))∈sphere (0:Space) R ↔ s=s₀)
    (round : ∀ y∈ball (B (s₀,1)) δ, G y=y-B (s₀,1)+κ • V) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          G (B (s,u.val))∈sphere (0:Space) R ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ := by
  apply narrow_ribbon_sphere_section_of_transverse_tangent B smooth G radiusPositive
    patchPositive interior (V:=V) (W:=κ • V) _ tangent single round
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_ne_zero normalNonzero (pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzero))

theorem narrow_ribbon_sphere_section_of_tangent
    (B : ℝ × ℝ → Space) (smooth : ContDiff ℝ 1 B)
    (G : Space ≃ₜ Space) {R κ δ s₀ : ℝ} {V : Space}
    (radiusPositive : 0<R) (normalPositive : 0<κ) (patchPositive : 0<δ)
    (interior : s₀∈Ioo (0:ℝ) 1) (nonzero : V≠0)
    (tangent : HasDerivAt (fun s => B (s,1)) V s₀)
    (single : ∀ s∈Icc (0:ℝ) 1, G (B (s,1))∈sphere (0:Space) R ↔ s=s₀)
    (round : ∀ y∈ball (B (s₀,1)) δ, G y=y-B (s₀,1)+κ • V) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          G (B (s,u.val))∈sphere (0:Space) R ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ :=
  narrow_ribbon_sphere_section_of_nonzero_tangent B smooth G radiusPositive
    normalPositive.ne' patchPositive interior nonzero tangent single round

theorem narrow_ribbon_sphere_section_with_linear_germ
    (B : ℝ × ℝ → Space) (smooth : ContDiff ℝ 1 B)
    (G : Space ≃ₜ Space) (L : Space ≃L[ℝ] Space)
    {R δ s₀ : ℝ} {V W : Space}
    (radiusPositive : 0<R) (patchPositive : 0<δ)
    (interior : s₀∈Ioo (0:ℝ) 1) (transverse : ⟪W,L V⟫_ℝ≠0)
    (tangent : HasDerivAt (fun s => B (s,1)) V s₀)
    (single : ∀ s∈Icc (0:ℝ) 1, G (B (s,1))∈sphere (0:Space) R ↔ s=s₀)
    (round : ∀ y∈ball (B (s₀,1)) δ, G y=L (y-B (s₀,1))+W) :
    ∃ (ε : ℝ) (hε : ε∈Ioo (0:ℝ) 1),
      ∃ root : Icc (1-ε) 1 → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : Icc (1-ε) 1, ∀ s∈Icc (0:ℝ) 1,
          G (B (s,u.val))∈sphere (0:Space) R ↔ s=(root u).val) ∧
        (root ⟨1,by constructor <;> linarith [hε.1]⟩).val=s₀ := by
  let B' := L ∘ B
  let G' := L.symm.toHomeomorph.trans G
  have near : ∀ᶠ y in 𝓝 (L (B (s₀,1))), L.symm y∈ball (B (s₀,1)) δ := by
    have h := L.symm.continuous.continuousAt.eventually
      (ball_mem_nhds (L.symm (L (B (s₀,1)))) patchPositive)
    simpa only [L.symm_apply_apply] using! h
  obtain ⟨ρ,ρpos,inside⟩ := Metric.mem_nhds_iff.mp near
  have round' : ∀ y∈ball (B' (s₀,1)) ρ, G' y=y-B' (s₀,1)+W := by
    intro y hy
    change G (L.symm y)=y-L (B (s₀,1))+W
    rw [round (L.symm y) (inside hy),map_sub,L.apply_symm_apply]
  have tangent' : HasDerivAt (fun s => B' (s,1)) (L V) s₀ :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s₀ tangent
  have single' : ∀ s∈Icc (0:ℝ) 1, G' (B' (s,1))∈sphere (0:Space) R ↔ s=s₀ := by
    intro s hs
    simpa [G',B'] using! single s hs
  obtain ⟨ε,hε,root,co,exactRoot,last⟩ :=
    narrow_ribbon_sphere_section_of_transverse_tangent B'
      (L.contDiff.comp smooth) G' radiusPositive ρpos interior transverse tangent' single' round'
  refine ⟨ε,hε,root,co,?_,last⟩
  intro u s hs
  simpa [G',B'] using! exactRoot u s hs

end
end Trefoil.Tangle
