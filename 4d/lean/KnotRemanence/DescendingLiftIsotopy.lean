module

public import KnotRemanence.DescendingHeightLift
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

abbrev ProjectionPlane := ℝ × ℝ

theorem pullProjection_continuous : Continuous pullProjection :=
  (continuous_apply 0).prodMk (continuous_apply 1)

theorem pullPoint_of_pullProjection (p : PullSpace) :
    pullPoint (pullProjection p).1 (pullProjection p).2 (p 2) = p := by
  funext i
  fin_cases i <;> rfl

def verticalAffineMap (a b : ProjectionPlane → ℝ) (p : PullSpace) : PullSpace :=
  pullPoint (p 0) (p 1) (a (pullProjection p)*p 2+b (pullProjection p))

def verticalAffineInv (a b : ProjectionPlane → ℝ) (p : PullSpace) : PullSpace :=
  pullPoint (p 0) (p 1) ((p 2-b (pullProjection p))/a (pullProjection p))

theorem verticalAffineMap_continuous {T : Type*} [TopologicalSpace T]
    (a b : T → ℝ) (p : T → PullSpace) (ha : Continuous a) (hb : Continuous b)
    (hp : Continuous p) :
    Continuous (fun t => pullPoint (p t 0) (p t 1) (a t*p t 2+b t)) := by
  apply continuous_pi
  intro i
  have h (j : Fin 3) : Continuous (fun t => p t j) :=
    (continuous_apply j).comp hp
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (ha.mul (h 2)).add hb

theorem verticalAffineInv_continuous {T : Type*} [TopologicalSpace T]
    (a b : T → ℝ) (p : T → PullSpace) (ha : Continuous a) (hb : Continuous b)
    (hp : Continuous p) (hne : ∀ t, a t ≠ 0) :
    Continuous (fun t => pullPoint (p t 0) (p t 1) ((p t 2-b t)/a t)) := by
  apply continuous_pi
  intro i
  have h (j : Fin 3) : Continuous (fun t => p t j) := (continuous_apply j).comp hp
  fin_cases i
  · exact h 0
  · exact h 1
  · exact ((h 2).sub hb).div ha hne

def verticalAffineHomeomorph (a b : ProjectionPlane → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hne : ∀ p, a p ≠ 0) : PullSpace ≃ₜ PullSpace where
  toFun := verticalAffineMap a b
  invFun := verticalAffineInv a b
  left_inv p := by
    have h : (a (pullProjection p)*p 2+b (pullProjection p)-b (pullProjection p)) /
        a (pullProjection p) = p 2 := by
      rw [add_sub_cancel_right,mul_comm,mul_div_cancel_right₀ _ (hne _)]
    change pullPoint (p 0) (p 1) ((a (pullProjection p)*p 2+b (pullProjection p)-
      b (pullProjection p))/a (pullProjection p)) = p
    rw [h]
    exact pullPoint_of_pullProjection p
  right_inv p := by
    have h : a (pullProjection p)*((p 2-b (pullProjection p))/a (pullProjection p)) +
        b (pullProjection p) = p 2 := by
      rw [mul_comm,div_mul_cancel₀ _ (hne _),sub_add_cancel]
    change pullPoint (p 0) (p 1) (a (pullProjection p)*((p 2-b (pullProjection p))/
      a (pullProjection p))+b (pullProjection p)) = p
    rw [h]
    exact pullPoint_of_pullProjection p
  continuous_toFun := verticalAffineMap_continuous _ _ _ (ha.comp pullProjection_continuous)
    (hb.comp pullProjection_continuous) continuous_id
  continuous_invFun := verticalAffineInv_continuous _ _ _ (ha.comp pullProjection_continuous)
    (hb.comp pullProjection_continuous) continuous_id (fun _ => hne _)

theorem verticalAffineScale_pos (a : ProjectionPlane → ℝ) (ha : ∀ p, 0 < a p)
    (t : unitInterval) (p : ProjectionPlane) : 0 < (1-(t:ℝ))+(t:ℝ)*a p := by
  by_cases h : (t:ℝ) = 0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm h)) (ha p))

def verticalAffineIsotopy (a b : ProjectionPlane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hpos : ∀ p, 0 < a p) : AmbientIsotopy PullSpace where
  homeomorph t := verticalAffineHomeomorph (fun p => (1-(t:ℝ))+(t:ℝ)*a p) (fun p => (t:ℝ)*b p)
    (continuous_const.add (ha.const_mul _)) (hb.const_mul _)
    (fun p => (verticalAffineScale_pos a hpos t p).ne')
  continuous := by
    have ht : Continuous (fun z : unitInterval × PullSpace => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hπ : Continuous (fun z : unitInterval × PullSpace => pullProjection z.2) :=
      pullProjection_continuous.comp continuous_snd
    exact verticalAffineMap_continuous _ _ _ ((continuous_const.sub ht).add (ht.mul (ha.comp hπ)))
      (ht.mul (hb.comp hπ)) continuous_snd
  continuous_symm := by
    have ht : Continuous (fun z : unitInterval × PullSpace => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hπ : Continuous (fun z : unitInterval × PullSpace => pullProjection z.2) :=
      pullProjection_continuous.comp continuous_snd
    exact verticalAffineInv_continuous _ _ _ ((continuous_const.sub ht).add (ht.mul (ha.comp hπ)))
      (ht.mul (hb.comp hπ)) continuous_snd (fun z => (verticalAffineScale_pos a hpos z.1 _).ne')
  start := by
    apply Homeomorph.ext
    intro p
    change pullPoint (p 0) (p 1) (((1-(0:ℝ))+0*a (pullProjection p))*p 2+
      0*b (pullProjection p)) = p
    simpa [pullProjection] using pullPoint_of_pullProjection p

theorem verticalAffineIsotopy_end (a b : ProjectionPlane → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hpos : ∀ p, 0 < a p) (p : PullSpace) :
    (verticalAffineIsotopy a b ha hb hpos).homeomorph 1 p = verticalAffineMap a b p := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change ((1-(1:ℝ))+1*a (pullProjection p))*p 2+1*b (pullProjection p) =
      a (pullProjection p)*p 2+b (pullProjection p)
    ring

/-- Extend prescribed positive factors at finitely many plane points. -/
theorem exists_positive_plane_extension {J : Type*} [Finite J] (p : J → ProjectionPlane)
    (hp : Function.Injective p) (values : J → ℝ) (hpos : ∀ j, 0 < values j) :
    ∃ a : ProjectionPlane → ℝ, Continuous a ∧ (∀ x, 0 < a x) ∧ ∀ j, a (p j) = values j := by
  let V := range p
  have hV : V.Finite := finite_range p
  letI : Finite V := hV.to_subtype
  let d : V → ℝ := fun x => Real.log (values (Classical.choose x.property))
  have hd (j : J) : d ⟨p j,j,rfl⟩ = Real.log (values j) := by
    have hh : Classical.choose (show p j ∈ V from ⟨j,rfl⟩) = j :=
      hp (Classical.choose_spec (show p j ∈ V from ⟨j,rfl⟩))
    exact congrArg (fun j => Real.log (values j)) hh
  obtain ⟨b,hb⟩ := (⟨d,continuous_of_discreteTopology⟩ : C(V,ℝ)).exists_restrict_eq hV.isClosed
  refine ⟨fun x => Real.exp (b x),Real.continuous_exp.comp b.continuous,fun _ => Real.exp_pos _,?_⟩
  intro j
  have he := congrArg (fun f : C(V,ℝ) => f ⟨p j,j,rfl⟩) hb
  change b (p j) = d ⟨p j,j,rfl⟩ at he
  change Real.exp (b (p j)) = values j
  rw [he,hd,Real.exp_log (hpos j)]

theorem PlanarPairedCurve.crossing_points_injective {J : Type*} (C : PlanarPairedCurve J) :
    Function.Injective (fun j => C.curve (C.endpoints (j,false))) := by
  intro j k he
  by_contra h
  have hne : C.endpoints (j,false) ≠ C.endpoints (k,false) :=
    C.injective_endpoints.ne (fun hh => h (congrArg Prod.fst hh))
  obtain ⟨l,b,hj,hk⟩ := C.complete _ _ hne he
  have h₁ := congrArg Prod.snd (C.injective_endpoints hj)
  have h₂ := congrArg Prod.snd (C.injective_endpoints hk)
  cases b <;> contradiction

theorem continuous_plane_factor_of_closed {p : ℝ → ProjectionPlane} (hc : Continuous p)
    (hclosed : IsClosedMap p) {f : ℝ → ℝ} (hf : Continuous f)
    (hEq : ∀ x y, p x = p y → f x = f y) :
    ∃ b : ProjectionPlane → ℝ, Continuous b ∧ ∀ t, b (p t) = f t := by
  let X := range p
  let q : ℝ → X := rangeFactorization p
  have hq : IsQuotientMap q := (hclosed.subtype_mk (fun x => ⟨x,rfl⟩)).isQuotientMap
    hc.rangeFactorization rangeFactorization_surjective
  let g : X → ℝ := fun z => f (Classical.choose z.property)
  have hg (t : ℝ) : g (q t) = f t := hEq _ _ (Classical.choose_spec (q t).property)
  have hcont : Continuous g := hq.continuous_iff.mpr (by
    have he : g ∘ q = f := funext hg
    rwa [he])
  obtain ⟨b,hb⟩ := (⟨g,hcont⟩ : C(X,ℝ)).exists_restrict_eq hclosed.isClosed_range
  refine ⟨b,b.continuous,fun t => ?_⟩
  have he := congrArg (fun d : C(X,ℝ) => d (q t)) hb
  exact he.trans (hg t)

/-- Standard long tails make the planar projection a closed map. -/
theorem planarProjection_closed_of_standard_tails (p : ℝ → ProjectionPlane) (hc : Continuous p)
    (R : ℝ) (htail : ∀ t, R ≤ |t| → p t = (t,0)) : IsClosedMap p := by
  intro s hs
  let outside : Set ℝ := {t | R ≤ |t|}
  let L : ℝ → ProjectionPlane := fun t => (t,0)
  have hdec : p '' s = p '' (Icc (-R) R ∩ s) ∪ L '' (outside ∩ s) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      by_cases habs : |t| ≤ R
      · exact Or.inl ⟨t,⟨abs_le.mp habs,ht⟩,rfl⟩
      · exact Or.inr ⟨t,⟨le_of_not_ge habs,ht⟩,(htail t (le_of_not_ge habs)).symm⟩
    · rintro (⟨t,⟨_,ht⟩,rfl⟩ | ⟨t,⟨ho,ht⟩,rfl⟩)
      · exact ⟨t,ht,rfl⟩
      · exact ⟨t,ht,htail t ho⟩
  have ho : IsClosed outside := isClosed_le continuous_const continuous_abs
  have hline : L '' (outside ∩ s) =
      Prod.fst ⁻¹' (outside ∩ s) ∩ Prod.snd ⁻¹' ({0} : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,rfl⟩
    · rintro ⟨ht,hz⟩
      exact ⟨z.1,ht,Prod.ext rfl (Set.mem_singleton_iff.mp hz).symm⟩
  rw [hdec,hline]
  exact ((isCompact_Icc.inter_right hs).image hc).isClosed.union
    (((ho.inter hs).preimage continuous_fst).inter (isClosed_singleton.preimage continuous_snd))

/-- All compatible lifts of one closed planar projection are ambient
isotopic. At each ordinary crossing match the positive ratio of the two
height gaps. The remaining vertical displacement is constant on fibers. -/
theorem PlanarPairedCurve.exists_height_isotopy {J : Type*} [Finite J]
    (C : PlanarPairedCurve J) (hclosed : IsClosedMap C.curve) (singular : J → Bool)
    (h₀ h₁ : ℝ → ℝ) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁)
    (H₀ : C.CompatibleHeights singular h₀) (H₁ : C.CompatibleHeights singular h₁) :
    ∃ F : AmbientIsotopy PullSpace,
      (∀ t, F.homeomorph 1 (pullPoint (C.curve t).1 (C.curve t).2 (h₀ t)) =
        pullPoint (C.curve t).1 (C.curve t).2 (h₁ t)) ∧
      ∀ (s : unitInterval) (t : ℝ), h₀ t = 0 → h₁ t = 0 →
        F.homeomorph s (pullPoint (C.curve t).1 (C.curve t).2 0) =
          pullPoint (C.curve t).1 (C.curve t).2 0 := by
  let gap (h : ℝ → ℝ) (j : J) := h (C.endpoints (j,false))-h (C.endpoints (j,true))
  let p (j : J) := C.curve (C.endpoints (j,false))
  let ratios (j : J) := if singular j then 1 else gap h₁ j / gap h₀ j
  have hgap (h : ℝ → ℝ) (H : C.CompatibleHeights singular h) (j : J) (hj : singular j = false) :
      0 < gap h j := by
    have he := H j
    simp only [hj,Bool.false_eq_true,ite_false] at he
    exact sub_pos.mpr he
  have hpos (j : J) : 0 < ratios j := by
    cases hj : singular j
    · simpa [ratios,hj] using div_pos (hgap _ H₁ j hj) (hgap _ H₀ j hj)
    · simp [ratios,hj]
  obtain ⟨a,ha,hapos,haj⟩ := exists_positive_plane_extension p C.crossing_points_injective ratios hpos
  let f (t : ℝ) := h₁ t-a (C.curve t)*h₀ t
  have hf : Continuous f := hc₁.sub ((ha.comp C.continuous).mul hc₀)
  have hpair (j : J) : f (C.endpoints (j,false)) = f (C.endpoints (j,true)) := by
    unfold f
    rw [← C.paired j]
    have h := haj j
    change a (C.curve (C.endpoints (j,false))) = ratios j at h
    rw [h]
    cases hj : singular j
    · have hz : ratios j * gap h₀ j = gap h₁ j :=
        by simpa [ratios,hj] using div_mul_cancel₀ (gap h₁ j) (hgap h₀ H₀ j hj).ne'
      dsimp [gap] at hz
      linear_combination -hz
    · have hL := H₀ j
      have hR := H₁ j
      simp only [hj,ite_true] at hL hR
      rw [hL,hR]
  have he (x y : ℝ) (hxy : C.curve x = C.curve y) : f x = f y := by
    by_cases h : x = y
    · rw [h]
    · obtain ⟨j,b,hx,hy⟩ := C.complete x y h hxy
      rw [hx,hy]
      cases b
      · exact hpair j
      · exact (hpair j).symm
  obtain ⟨b,hb,hbf⟩ := continuous_plane_factor_of_closed C.continuous hclosed hf he
  refine ⟨verticalAffineIsotopy a b ha hb hapos,?_ ,?_⟩
  · intro t
    rw [verticalAffineIsotopy_end]
    funext i
    fin_cases i
    · rfl
    · rfl
    · change a (C.curve t)*h₀ t+b (C.curve t) = h₁ t
      rw [hbf]
      unfold f
      ring
  · intro s t h0 h1
    have hz : b (C.curve t) = 0 := by rw [hbf]; simp [f,h0,h1]
    funext i
    fin_cases i
    · rfl
    · rfl
    · change ((1-(s:ℝ))+(s:ℝ)*a (C.curve t))*0+(s:ℝ)*b (C.curve t) = 0
      simp [hz]

theorem PlanarPairedCurve.ambientRelated_heights {J : Type*} [Finite J]
    (C : PlanarPairedCurve J) (hclosed : IsClosedMap C.curve) (singular : J → Bool)
    (h₀ h₁ : ℝ → ℝ) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁)
    (H₀ : C.CompatibleHeights singular h₀) (H₁ : C.CompatibleHeights singular h₁) :
    AmbientRelated (fun t => pullPoint (C.curve t).1 (C.curve t).2 (h₀ t))
      (fun t => pullPoint (C.curve t).1 (C.curve t).2 (h₁ t)) := by
  obtain ⟨F,hF,_⟩ := C.exists_height_isotopy hclosed singular h₀ h₁ hc₀ hc₁ H₀ H₁
  exact ⟨F,hF⟩

end
end KnotRemanence
