module

public import KnotRemanence.AmbientPolygonMotion

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

def timeClamp (a b t : unitInterval) : unitInterval :=
  ⟨max (a:ℝ) (min (b:ℝ) (t:ℝ)),
    a.property.1.trans (le_max_left _ _),
    max_le a.property.2 ((min_le_left _ _).trans b.property.2)⟩

theorem timeClamp_continuous (a b : unitInterval) : Continuous (timeClamp a b) :=
  (continuous_const.max (continuous_const.min continuous_subtype_val)).subtype_mk _

theorem timeClamp_mem {a b : unitInterval} (hab : a ≤ b) (t : unitInterval) :
    timeClamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem timeClamp_of_le_left (a b t : unitInterval) (ht : t ≤ a) : timeClamp a b t = a := by
  apply Subtype.ext
  exact max_eq_left ((min_le_right _ _).trans ht)

theorem timeClamp_of_mem (a b t : unitInterval) (ha : a ≤ t) (hb : t ≤ b) :
    timeClamp a b t = t := by
  apply Subtype.ext
  change max (a:ℝ) (min (b:ℝ) (t:ℝ)) = t
  rw [min_eq_right (show (t:ℝ) ≤ b from hb),max_eq_right (show (a:ℝ) ≤ t from ha)]

theorem timeClamp_of_le_right {a b : unitInterval} (hab : a ≤ b) (t : unitInterval) (ht : b ≤ t) :
    timeClamp a b t = b := by
  apply Subtype.ext
  change max (a:ℝ) (min (b:ℝ) (t:ℝ)) = b
  rw [min_eq_left (show (b:ℝ) ≤ t from ht),max_eq_right (show (a:ℝ) ≤ b from hab)]

variable {Y : Type*} [TopologicalSpace Y]

def AmbientIsotopy.truncate (H : AmbientIsotopy Y) (b : unitInterval) : AmbientIsotopy Y where
  homeomorph t := H.homeomorph (timeClamp 0 b t)
  continuous := H.continuous.comp (((timeClamp_continuous _ _).comp continuous_fst).prodMk continuous_snd)
  continuous_symm := H.continuous_symm.comp
    (((timeClamp_continuous _ _).comp continuous_fst).prodMk continuous_snd)
  start := by rw [timeClamp_of_le_left _ _ _ le_rfl,H.start]

/-- Clamping time to a subinterval of a local chart and normalizing at the left
endpoint gives an ambient isotopy supported in that time interval. -/
def ambientChartStep {U : Set unitInterval} (a b : unitInterval) (hab : a ≤ b)
    (hU : Icc a b ⊆ U) (J : U → Y ≃ₜ Y)
    (hJ : Continuous (fun z : U × Y => J z.1 z.2))
    (hK : Continuous (fun z : U × Y => (J z.1).symm z.2)) : AmbientIsotopy Y := by
  let c (t : unitInterval) : U := ⟨timeClamp a b t,hU (timeClamp_mem hab t)⟩
  have hc : Continuous c := (timeClamp_continuous a b).subtype_mk _
  let j := J ⟨a,hU ⟨le_rfl,hab⟩⟩
  refine { homeomorph := fun t => j.symm.trans (J (c t))
           continuous := hJ.comp ((hc.comp continuous_fst).prodMk
             (j.symm.continuous.comp continuous_snd))
           continuous_symm := j.continuous.comp (hK.comp
             ((hc.comp continuous_fst).prodMk continuous_snd))
           start := ?_ }
  have he : c 0 = ⟨a,hU ⟨le_rfl,hab⟩⟩ := Subtype.ext (timeClamp_of_le_left a b 0 unitInterval.nonneg')
  rw [he]
  exact j.symm_trans_self

theorem ambientChartStep_before {U : Set unitInterval} (a b t : unitInterval) (hab : a ≤ b)
    (hU : Icc a b ⊆ U) (J : U → Y ≃ₜ Y)
    (hJ : Continuous (fun z : U × Y => J z.1 z.2))
    (hK : Continuous (fun z : U × Y => (J z.1).symm z.2)) (ht : t ≤ a) :
    (ambientChartStep a b hab hU J hJ hK).homeomorph t = Homeomorph.refl Y := by
  let ja := J ⟨a,hU ⟨le_rfl,hab⟩⟩
  change ja.symm.trans (J ⟨timeClamp a b t,hU (timeClamp_mem hab t)⟩) = _
  have he : (⟨timeClamp a b t,hU (timeClamp_mem hab t)⟩ : U) =
    ⟨a,hU ⟨le_rfl,hab⟩⟩ := Subtype.ext (timeClamp_of_le_left a b t ht)
  rw [he]
  exact ja.symm_trans_self

theorem ambientChartStep_apply {X : Type*} {U : Set unitInterval}
    (a b : unitInterval) (hab : a ≤ b)
    (hU : Icc a b ⊆ U) (J : U → Y ≃ₜ Y)
    (hJ : Continuous (fun z : U × Y => J z.1 z.2))
    (hK : Continuous (fun z : U × Y => (J z.1).symm z.2))
    (f : unitInterval → X → Y) (c : unitInterval)
    (he : ∀ u : U, ∀ x, J u (f c x) = f u.val x) (t : unitInterval) (x : X) :
    (ambientChartStep a b hab hU J hJ hK).homeomorph t (f a x) =
      f (timeClamp a b t) x := by
  let ja := J ⟨a,hU ⟨le_rfl,hab⟩⟩
  let jt := J ⟨timeClamp a b t,hU (timeClamp_mem hab t)⟩
  change jt (ja.symm (f a x)) = _
  have ha : ja (f c x) = f a x := he _ x
  have ht : jt (f c x) = f (timeClamp a b t) x := he _ x
  rw [← ha,ja.symm_apply_apply,ht]

theorem interval_subset_time_ball (c a b : unitInterval) (r : ℝ)
    (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r) :
    Icc a b ⊆ Metric.ball c r := by
  intro t ht
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt] at ha hb ⊢
  have h₁ : (a:ℝ) ≤ t := ht.1
  have h₂ : (t:ℝ) ≤ b := ht.2
  exact ⟨by linarith [ha.1],by linarith [hb.2]⟩

/-- Local jointly continuous ambient charts along a path give a single
ambient isotopy realizing the specified embedded path at every time. -/
theorem ambient_isotopy_from_local_charts {X : Type*} (f : unitInterval → X → Y)
    (hloc : ∀ c : unitInterval, ∃ r : ℝ, 0 < r ∧
      let U := Metric.ball c r
      ∃ J : U → Y ≃ₜ Y,
        Continuous (fun z : U × Y => J z.1 z.2) ∧
        Continuous (fun z : U × Y => (J z.1).symm z.2) ∧
        ∀ (t : U) x, J t (f c x) = f t.val x) :
    ∃ H : AmbientIsotopy Y, ∀ t x, H.homeomorph t (f 0 x) = f t x := by
  let S (v : unitInterval) : Prop := ∃ H : AmbientIsotopy Y,
    ∀ t ≤ v, ∀ x, H.homeomorph t (f 0 x) = f t x
  have hzero : S 0 := by
    refine ⟨AmbientIsotopy.refl Y,fun t ht x => ?_⟩
    have he : t = 0 := le_antisymm ht unitInterval.nonneg'
    subst t
    rfl
  have hdown {a b : unitInterval} (hab : a ≤ b) (hb : S b) : S a := by
    obtain ⟨H,hH⟩ := hb
    exact ⟨H,fun t ht => hH t (ht.trans hab)⟩
  have hglue (c : unitInterval) (r : ℝ)
      (J : ↥(Metric.ball c r) → Y ≃ₜ Y)
      (hJ : Continuous (fun z : ↥(Metric.ball c r) × Y => J z.1 z.2))
      (hK : Continuous (fun z : ↥(Metric.ball c r) × Y => (J z.1).symm z.2))
      (he : ∀ (t : ↥(Metric.ball c r)) x, J t (f c x) = f t.val x)
      {a b : unitInterval} (hab : a ≤ b) (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r)
      (hSa : S a) : S b := by
    obtain ⟨H,hH⟩ := hSa
    have hU := interval_subset_time_ball c a b r ha hb
    let G := ambientChartStep a b hab hU J hJ hK
    refine ⟨(H.truncate a).trans G,fun t ht x => ?_⟩
    change G.homeomorph t (H.homeomorph (timeClamp 0 a t) (f 0 x)) = f t x
    by_cases hta : t ≤ a
    · rw [timeClamp_of_mem 0 a t unitInterval.nonneg' hta,hH t hta]
      change (ambientChartStep a b hab hU J hJ hK).homeomorph t (f t x) = _
      rw [ambientChartStep_before a b t hab hU J hJ hK hta]
      rfl
    · have hat : a ≤ t := le_of_not_ge hta
      rw [timeClamp_of_le_right unitInterval.nonneg' t hat,hH a le_rfl]
      change (ambientChartStep a b hab hU J hJ hK).homeomorph t (f a x) = _
      rw [ambientChartStep_apply a b hab hU J hJ hK f c he, timeClamp_of_mem a b t hat ht]
  have hlocal : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 (by
    intro c
    obtain ⟨r,hr,J,hJ,hK,he⟩ := hloc c
    have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
    filter_upwards [Metric.ball_mem_nhds c hr] with t ht
    apply propext
    constructor
    · intro h
      exact (le_total c t).elim (fun hct => hdown hct h)
        (fun htc => hglue c r J hJ hK he htc ht hc h)
    · intro h
      exact (le_total t c).elim (fun htc => hdown htc h)
        (fun hct => hglue c r J hJ hK he hct hc ht h))
  have hfinal : S 1 := by rw [hlocal.apply_eq_of_preconnectedSpace 1 0]; exact hzero
  obtain ⟨H,hH⟩ := hfinal
  exact ⟨H,fun t => hH t unitInterval.le_one'⟩

/-- Extend an arbitrary continuous nonsingular polygon motion to a continuous
ambient isotopy of all of R³, agreeing with that exact motion at every time. -/
theorem CyclicPolygon.simple_motion_extends_ambient
    {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I]
    (P : CyclicPolygon I (Fin 3 → ℝ)) (p : unitInterval → I → Fin 3 → ℝ)
    (hp : ∀ i, Continuous (fun t => p t i))
    (hs : ∀ t, (P.withPoints (p t)).HasSimpleEdges) :
    ∃ H : AmbientIsotopy (Fin 3 → ℝ), ∀ t x : _,
      H.homeomorph t ((P.withPoints (p 0)).realization x) = (P.withPoints (p t)).realization x := by
  let f (t : unitInterval) : CyclicEdgeDomain P.next → Fin 3 → ℝ :=
    (P.withPoints (p t)).realization
  change ∃ H : AmbientIsotopy (Fin 3 → ℝ), ∀ t x, H.homeomorph t (f 0 x) = f t x
  apply ambient_isotopy_from_local_charts f
  intro c
  obtain ⟨ε,hε,H,hH,hK,he⟩ := (P.withPoints (p c)).exists_local_ambient_family (hs c)
  have hclose (i : I) : ∀ᶠ t in 𝓝 c, ‖p t i-p c i‖ ≤ ε := by
    have hcont : Continuous (fun t => ‖p t i-p c i‖) := ((hp i).sub continuous_const).norm
    have hlt : ‖p c i-p c i‖ < ε := by simpa
    exact (hcont.continuousAt.eventually_lt continuousAt_const hlt).mono (fun _ hx => hx.le)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hclose)
  let q (t : ↥(Metric.ball c r)) :
      {q : I → Fin 3 → ℝ // ∀ i, ‖q i-p c i‖ ≤ ε} := ⟨p t.val,hball t.property⟩
  have hq : Continuous q := (((continuous_pi hp).comp continuous_subtype_val)).subtype_mk _
  refine ⟨r,hr,H ∘ q,hH.comp ((hq.comp continuous_fst).prodMk continuous_snd),
    hK.comp ((hq.comp continuous_fst).prodMk continuous_snd),fun t x => ?_⟩
  exact he (q t) x

end
end KnotRemanence
