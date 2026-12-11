import TrexagonCompat
import PhysicalRibbonSphere

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {K : AnalyticKnot} {E : OneHole.Event K}

theorem narrow_sphere_sections_near_event_family (C : MarkedCrossingChart E.toCrossingWindow)
    (smooth : ∀ s, ContDiff ℝ 1 (C.box s))
    (G : ℝ → Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (R : C(ℝ,ℝ)) (N : C(ℝ,Space))
    (jointG : Continuous (fun p : ℝ × Space => G p.1 p.2))
    (jointL : Continuous (fun p : ℝ × Space => L p.1 p.2))
    {c δ : ℝ} (radiusPositive : 0<R E.b) (normalNonzero : c≠0) (patchPositive : 0<δ)
    (baseNormal : N E.b=c • L E.b (K.curve E.b-K.curve E.a))
    (distinct : K.curve E.a≠K.curve E.b)
    (single : (G E.b ⁻¹' sphere (0:Space) (R E.b)) ∩
      (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)=
        {edge (K.curve E.a) (K.curve E.b) C.w})
    (round : ∀ᶠ s in 𝓝 E.b,
      ∀ y∈ball (edge (K.curve E.a) (K.curve E.b) C.w) δ,
        G s y=L s (y-edge (K.curve E.a) (K.curve E.b) C.w)+N s) :
    ∀ᶠ s in 𝓝 E.b, ∃ q : Time, q.val<1 ∧
      Nonempty (SpanningSphereSection
        (narrowBand (C.box s ∘ chordBand (C.height s)) q) (G s) (R s)) := by
  let A := K.curve E.a
  let U := K.curve E.b-A
  let Q := edge A (K.curve E.b) C.w
  let V (s : ℝ) := (-2*C.radius/C.scale s) • (K.curve s-A)
  let f (p : ℝ × ℝ) := ‖G p.2 (C.extendedUpperRail p)‖^2-(R p.2)^2
  let df (p : ℝ × ℝ) := 2*⟪L p.2 (C.extendedUpperRail p-Q)+N p.2,L p.2 (V p.2)⟫_ℝ
  have railContinuous := C.extendedUpperRail_continuous
  have continuousF : Continuous f :=
    ((jointG.comp (continuous_snd.prodMk railContinuous)).norm.pow 2).sub
      ((R.continuous.comp continuous_snd).pow 2)
  have scaleNonzero : C.scale E.b≠0 := by rw [C.atEvent.2.2]; norm_num
  have continuousV : ContinuousAt V E.b :=
    (continuousAt_const.div C.scale.continuous.continuousAt scaleNonzero).smul
      ((K.analytic.contDiff (n:=1)).continuous.continuousAt.sub continuousAt_const)
  have continuousLV : ContinuousAt (fun s => L s (V s)) E.b :=
    jointL.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousV) rfl
  have continuousDf : ContinuousAt df (1/2,E.b) := by
    have value : Continuous (fun p : ℝ × ℝ => L p.2 (C.extendedUpperRail p-Q)+N p.2) :=
      (jointL.comp (continuous_snd.prodMk (railContinuous.sub continuous_const))).add
        (N.continuous.comp continuous_snd)
    change ContinuousAt
      (fun p : ℝ × ℝ => 2*⟪L p.2 (C.extendedUpperRail p-Q)+N p.2,L p.2 (V p.2)⟫_ℝ) (1/2,E.b)
    exact continuousAt_const.mul (value.continuousAt.inner
      (continuousLV.comp_of_eq
        (continuousAt_snd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (1/2,E.b)) rfl))
  have atEvent (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
      C.extendedUpperRail (z,E.b)=edge A (K.curve E.b) (C.w+C.radius*(1-2*z)) := by
    have given := (C.marks.self_of_nhds ⟨z,hz⟩).2.2.2
    simpa [extendedUpperRail,physicalBandExtension,chordBandExtension,crossingStrand,
      C.atEvent.2.2,A] using given
  have atCenter : C.extendedUpperRail (1/2,E.b)=Q := by
    rw [atEvent (1/2) (by constructor <;> norm_num)]
    change edge A (K.curve E.b) (C.w+C.radius*(1-2*(1/2)))=edge A (K.curve E.b) C.w
    norm_num
  have sphereZero (p : ℝ × ℝ) (rp : 0<R p.2) :
      f p=0 ↔ G p.2 (C.extendedUpperRail p)∈sphere (0:Space) (R p.2) := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [f]
    constructor
    · intro eq
      nlinarith [norm_nonneg (G p.2 (C.extendedUpperRail p))]
    · intro eq
      rw [eq]
      ring
  have onlyZero : ∀ z∈Icc (0:ℝ) 1, f (z,E.b)=0 ↔ z=1/2 := by
    intro z hz
    rw [sphereZero (z,E.b) radiusPositive,atEvent z hz]
    have marks := C.marks.self_of_nhds ⟨z,hz⟩
    have inside : C.w+C.radius*(1-2*z)∈Icc (0:ℝ) 1 := by
      have h := marks.2.1
      simpa only [C.atEvent.2.2,div_one] using! Ioo_subset_Icc_self h
    constructor
    · intro hit
      have member : edge A (K.curve E.b) (C.w+C.radius*(1-2*z))∈
          (G E.b ⁻¹' sphere (0:Space) (R E.b)) ∩ (edge A (K.curve E.b) '' Icc (0:ℝ) 1) :=
        ⟨hit,_,inside,rfl⟩
      rw [single,mem_singleton_iff] at member
      have params := chord_parameter_injective distinct member
      nlinarith [C.positive]
    · intro eq
      rw [eq,show C.w+C.radius*(1-2*(1/2))=C.w by ring]
      have member : edge A (K.curve E.b) C.w∈
          (G E.b ⁻¹' sphere (0:Space) (R E.b)) ∩ (edge A (K.curve E.b) '' Icc (0:ℝ) 1) := by
        rw [single]
        exact mem_singleton _
      exact member.1
  have nonzeroDf : df (1/2,E.b)≠0 := by
    change 2*⟪L E.b (C.extendedUpperRail (1/2,E.b)-Q)+N E.b,L E.b (V E.b)⟫_ℝ≠0
    rw [atCenter,sub_self,map_zero,zero_add,baseNormal]
    have atV : V E.b=(-2*C.radius) • U := by simp only [V,C.atEvent.2.2,div_one,U]
    change 2*⟪c • L E.b U,L E.b (V E.b)⟫_ℝ≠0
    rw [atV,map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have nonzeroLU : L E.b U≠0 := fun eq =>
      (sub_ne_zero.mpr distinct.symm) ((L E.b).injective (eq.trans (map_zero (L E.b)).symm))
    exact mul_ne_zero (by norm_num) (mul_ne_zero normalNonzero
      (mul_ne_zero (mul_ne_zero (by norm_num) C.positive.ne')
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzeroLU))))
  have inPatch : ∀ᶠ p : ℝ × ℝ in 𝓝 (1/2,E.b), C.extendedUpperRail p∈ball Q δ := by
    have near := railContinuous.continuousAt.eventually
      (ball_mem_nhds (C.extendedUpperRail (1/2,E.b)) patchPositive)
    simpa only [atCenter] using! near
  have marksNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (1/2,E.b),
      ∀ z : Time,
        let i' := C.v+C.shift p.2+C.radius*(1-2*(z:ℝ))
        let w' := (C.w+C.radius*(1-2*(z:ℝ)))/C.scale p.2
        i'∈Ioo (0:ℝ) 1 ∧ w'∈Ioo (0:ℝ) 1 ∧
        C.box p.2 (z.val,0)=edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) i' ∧
        C.box p.2 (z.val,crossingStrand (C.height p.2) z)=edge (K.curve E.a) (K.curve p.2) w' :=
    (continuous_snd.continuousAt : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (1/2,E.b)).tendsto.eventually C.marks
  have interiorNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (1/2,E.b), p.1∈Ioo (0:ℝ) 1 :=
    continuousAt_fst.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have roundNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (1/2,E.b),
      ∀ y∈ball Q δ, G p.2 y=L p.2 (y-Q)+N p.2 :=
    (continuous_snd.continuousAt : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (1/2,E.b)).tendsto.eventually round
  have derivativeF : ∀ᶠ p : ℝ × ℝ in 𝓝 (1/2,E.b),
      HasDerivAt (fun z => f (z,p.2)) (df p) p.1 := by
    filter_upwards [inPatch,marksNear,interiorNear,roundNear] with p hp marked pint rounded
    have tangent := C.extendedUpperRail_hasDerivAt marked pint
    have substitute : ∀ᶠ z in 𝓝 p.1,
        G p.2 (C.extendedUpperRail (z,p.2))=L p.2 (C.extendedUpperRail (z,p.2)-Q)+N p.2 := by
      have near : ∀ᶠ z in 𝓝 p.1, C.extendedUpperRail (z,p.2)∈ball Q δ :=
        (railContinuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
          (isOpen_ball.mem_nhds hp)
      exact near.mono (fun z hz => rounded _ hz)
    have hd := (((L p.2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
      (tangent.sub_const Q)).add_const (N p.2)).norm_sq.sub_const ((R p.2)^2)
    apply hd.congr_of_eventuallyEq
    exact substitute.mono (fun z hz => by dsimp [f]; rw [hz])
  obtain ⟨η,ηpos,root,continuousRoot,exactRoot,rootTransverse,base⟩ :=
    uniform_transverse_root f df continuousF (by constructor <;> norm_num)
      onlyZero continuousDf nonzeroDf derivativeF
  let center : closedBall E.b η := ⟨E.b,mem_closedBall_self ηpos.le⟩
  have pointContinuous : Continuous
      (fun u : closedBall E.b η => C.extendedUpperRail ((root u).val,u.val)) :=
    railContinuous.comp ((continuous_subtype_val.comp continuousRoot).prodMk continuous_subtype_val)
  have pointBase : C.extendedUpperRail ((root center).val,center.val)=Q := by
    rw [base]
    exact atCenter
  obtain ⟨ζ,ζpos,pointNear⟩ := Metric.continuousAt_iff.mp pointContinuous.continuousAt
    (δ/2) (half_pos patchPositive)
  have small : ∀ᶠ s in 𝓝 E.b, dist s E.b<min η ζ := ball_mem_nhds _ (lt_min ηpos ζpos)
  have radiusNear : ∀ᶠ s in 𝓝 E.b, 0<R s :=
    R.continuous.continuousAt.eventually (Ioi_mem_nhds radiusPositive)
  filter_upwards [C.marks,small,round,radiusNear] with s marked hs rounded rp
  let u : closedBall E.b η := ⟨s,(hs.trans_le (min_le_left ..)).le⟩
  let z := (root u).val
  let P := C.extendedUpperRail (z,s)
  let W := L s (P-Q)+N s
  have zinterior : z∈Ioo (0:ℝ) 1 := (root u).property
  have Pnear : dist P Q<δ/2 := by
    have close : dist u center<ζ := hs.trans_le (min_le_right ..)
    simpa only [pointBase] using! pointNear close
  have tangent : HasDerivAt
      (fun t => physicalBandExtension (C.box s) (C.height s) (t,1)) (V s) z :=
    C.extendedUpperRail_hasDerivAt marked zinterior
  have transverse : ⟪W,L s (V s)⟫_ℝ≠0 := by
    intro eq
    have dn := rootTransverse u
    apply dn
    change 2*⟪W,L s (V s)⟫_ℝ=0
    rw [eq,mul_zero]
  have singleRail : ∀ t∈Icc (0:ℝ) 1,
      G s (physicalBandExtension (C.box s) (C.height s) (t,1))∈sphere (0:Space) (R s) ↔ t=z := by
    intro t ht
    exact (sphereZero (t,s) rp).symm.trans (exactRoot u t ht)
  have newRound : ∀ y∈ball P (δ/2), G s y=L s (y-P)+W := by
    intro y hy
    change dist y P<δ/2 at hy
    have ynear : y∈ball Q δ :=
      (dist_triangle y P Q).trans_lt (by linarith [hy,Pnear])
    rw [rounded y ynear]
    dsimp [W,Q,A]
    simp only [map_sub]
    abel
  obtain ⟨ε,hε,widthRoot,continuousWidth,exactWidth,_⟩ :=
    narrow_ribbon_sphere_section_with_linear_germ
      (physicalBandExtension (C.box s) (C.height s))
      (physicalBandExtension_smooth _ _ (smooth s)) (G s) (L s) rp (half_pos patchPositive)
      zinterior transverse tangent singleRail newRound
  obtain ⟨sec⟩ := spanningSphereSection_of_strip
    (physicalBandExtension (C.box s) (C.height s)) (G s) hε widthRoot continuousWidth exactWidth
  let q : Time := ⟨1-ε,by constructor <;> linarith [hε.1,hε.2]⟩
  have bandEq : narrowBand (C.box s ∘ chordBand (C.height s)) q=
      (fun p : Time × Time => physicalBandExtension (C.box s) (C.height s)
        (p.1.val,1-ε+ε*p.2.val)) := by
    funext p
    change physicalBandExtension (C.box s) (C.height s)
      (p.1.val,q.val+(1-q.val)*p.2.val)=_
    dsimp only [q]
    rw [show 1-(1-ε)=ε by ring]
  exact ⟨q,by change 1-ε<1; linarith [hε.1],bandEq.symm ▸ ⟨sec⟩⟩

end
end Trefoil.Tangle.MarkedCrossingChart
