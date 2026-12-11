module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Constructions
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! Simultaneous choice of intermediate configurations for coordinate paths.
Closed forbidden sets with dense complements are inputs; the geometric dimension
estimates supplying those inputs are not asserted in this module. -/

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

theorem finite_open_dense_intersection {X C : Type*} [TopologicalSpace X]
    (s : Finset C) (U : C → Set X) (ho : ∀ c, IsOpen (U c)) (hd : ∀ c, Dense (U c)) :
    IsOpen {x | ∀ c ∈ s, x ∈ U c} ∧ Dense {x | ∀ c ∈ s, x ∈ U c} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    have he : {x | ∀ i ∈ insert c s, x ∈ U i} = U c ∩ {x | ∀ i ∈ s, x ∈ U i} := by
      ext x
      simp
    rw [he]
    exact ⟨(ho c).inter ih.1, (hd c).inter_of_isOpen_left ih.2 (ho c)⟩

def coordinateProjection {I J : Type*} (e : J ↪ I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (e j))

theorem coordinateProjection_apply {I J : Type*} (e : J ↪ I) (x : I → ℝ) (j : J) :
    coordinateProjection e x j = x (e j) := rfl

theorem coordinateProjection_surjective {I J : Type*} (e : J ↪ I) :
    Function.Surjective (coordinateProjection e) := by
  intro y
  refine ⟨Function.extend e y (fun _ => 0), ?_⟩
  funext j
  exact e.injective.extend_apply y (fun _ => 0) j

theorem coordinateProjection_isOpenMap {I J : Type*} [Fintype I] [Fintype J] (e : J ↪ I) :
    IsOpenMap (coordinateProjection e) :=
  (coordinateProjection e).isOpenMap (coordinateProjection_surjective e)

/-- Any prescribed nonempty open set of possible anchors contains a choice
avoiding finitely many closed exceptional sets under coordinate projections. -/
theorem exists_simultaneously_good_coordinates
    {I C : Type*} [Fintype I] [Fintype C] (J : C → Type*) [∀ c, Fintype (J c)]
    (e : ∀ c, J c ↪ I) (bad : ∀ c, Set (J c → ℝ))
    (hc : ∀ c, IsClosed (bad c)) (hd : ∀ c, Dense (bad c)ᶜ)
    (U : Set (I → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ c, coordinateProjection (e c) x ∉ bad c := by
  classical
  let good : C → Set (I → ℝ) := fun c => (coordinateProjection (e c)) ⁻¹' (bad c)ᶜ
  have hopen : ∀ c, IsOpen (good c) := fun c => (hc c).isOpen_compl.preimage
    (coordinateProjection (e c)).continuous
  have hdense : ∀ c, Dense (good c) := fun c =>
    (hd c).preimage (coordinateProjection_isOpenMap (e c))
  have h := (finite_open_dense_intersection Finset.univ good hopen hdense).2
  obtain ⟨x, hxU, hx⟩ := h.inter_open_nonempty U hU hne
  exact ⟨x, hxU, fun c => hx c (Finset.mem_univ c)⟩

/-- Select each output coordinate from either of two anchor configurations. -/
def cornerEmbedding {m n : ℕ} (left right : Fin m) (cut : ℕ) : Fin n ↪ (Fin m × Fin n) where
  toFun i := (if i.val < cut then right else left, i)
  inj' := by intro i j h; exact congrArg Prod.snd h

def stationaryEmbedding {m n : ℕ} (left right : Fin m) (j : Fin n) :
    {i : Fin n // i ≠ j} ↪ (Fin m × Fin n) where
  toFun i := cornerEmbedding left right j.val i.val
  inj' := by
    intro i k h
    exact Subtype.ext ((cornerEmbedding left right j.val).injective h)

def corner {m n : ℕ} (left right : Fin m) (cut : ℕ)
    (anchors : (Fin m × Fin n) → ℝ) : Fin n → ℝ :=
  coordinateProjection (cornerEmbedding left right cut) anchors

theorem corner_zero {m n : ℕ} (left right : Fin m) (anchors : (Fin m × Fin n) → ℝ) :
    corner left right 0 anchors = fun i => anchors (left, i) := by
  funext i
  simp [corner, coordinateProjection, cornerEmbedding]

theorem corner_end {m n : ℕ} (left right : Fin m) (anchors : (Fin m × Fin n) → ℝ) :
    corner left right n anchors = fun i => anchors (right, i) := by
  funext i
  simp [corner, coordinateProjection, cornerEmbedding]

/-- The closure of the projection of bad configurations onto stationary coordinates. -/
def badStationary {n : ℕ} (B : Set (Fin n → ℝ)) (j : Fin n) :
    Set ({i : Fin n // i ≠ j} → ℝ) :=
  closure ((fun x : Fin n → ℝ => fun i : {i : Fin n // i ≠ j} => x i.val) '' B)

/-- Avoiding the projected bad set excludes every bad point on the entire
coordinate line, not only its endpoints. -/
theorem coordinate_line_avoids_bad {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) (B : Set (Fin n → ℝ))
    (hgood : coordinateProjection (stationaryEmbedding left right j) anchors ∉ badStationary B j)
    (t : ℝ) : Function.update (corner left right j.val anchors) j t ∉ B := by
  classical
  intro hb
  apply hgood
  apply subset_closure
  refine ⟨Function.update (corner left right j.val anchors) j t, hb, ?_⟩
  funext i
  simp only [Function.update_of_ne i.property]
  rfl

def coordinateStep {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) (t : ℝ) : Fin n → ℝ :=
  Function.update (corner left right j.val anchors) j
    ((1 - t) * anchors (left, j) + t * anchors (right, j))

theorem coordinateStep_start {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) :
    coordinateStep left right j anchors 0 = corner left right j.val anchors := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [coordinateStep, corner, coordinateProjection, cornerEmbedding]
  · simp [coordinateStep, hi]

theorem coordinateStep_end {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) :
    coordinateStep left right j anchors 1 = corner left right (j.val + 1) anchors := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [coordinateStep, corner, coordinateProjection, cornerEmbedding]
  · have hv : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp only [coordinateStep, Function.update_of_ne hi, corner, coordinateProjection_apply,
      cornerEmbedding, Function.Embedding.coeFn_mk]
    split <;> split <;> first | rfl | omega

theorem coordinateStep_continuous {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) : Continuous (coordinateStep left right j anchors) := by
  apply continuous_pi
  intro i
  by_cases hi : i = j
  · subst i
    simp only [coordinateStep, Function.update_self]
    fun_prop
  · simp only [coordinateStep, Function.update_of_ne hi]
    fun_prop

def InParameterBox {n : ℕ} (lo hi x : Fin n → ℝ) : Prop :=
  ∀ i, x i ∈ Ioo (lo i) (hi i)

theorem corner_in_box {m n : ℕ} (left right : Fin m) (cut : ℕ)
    (anchors : (Fin m × Fin n) → ℝ) (lo hi : Fin n → ℝ)
    (hL : InParameterBox lo hi (fun i => anchors (left, i)))
    (hR : InParameterBox lo hi (fun i => anchors (right, i))) :
    InParameterBox lo hi (corner left right cut anchors) := by
  intro i
  change anchors (if i.val < cut then right else left, i) ∈ Ioo (lo i) (hi i)
  split
  · exact hR i
  · exact hL i

theorem interpolate_in_open_interval {lo hi a b t : ℝ}
    (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) (ht : t ∈ Icc 0 1) :
    (1 - t) * a + t * b ∈ Ioo lo hi := by
  by_cases hz : t = 0
  · simpa [hz] using ha
  have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1.le)
  have h₂ := mul_pos hp (sub_pos.mpr hb.1)
  have h₃ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2.le)
  have h₄ := mul_pos hp (sub_pos.mpr hb.2)
  constructor <;> nlinarith

theorem coordinateStep_in_box {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) (lo hi : Fin n → ℝ)
    (hL : InParameterBox lo hi (fun i => anchors (left, i)))
    (hR : InParameterBox lo hi (fun i => anchors (right, i)))
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    InParameterBox lo hi (coordinateStep left right j anchors t) := by
  intro i
  by_cases hij : i = j
  · subst i
    simpa only [coordinateStep, Function.update_self] using
      interpolate_in_open_interval (hL j) (hR j) ht
  · simpa only [coordinateStep, Function.update_of_ne hij] using
      corner_in_box left right j.val anchors lo hi hL hR i

/-- Corner constraints use all coordinates; line constraints omit the coordinate
that moves. Both are ordinary injective coordinate selections from the anchors. -/
def AnchorCoordinates {E : Type*} (n : ℕ) : (E × Fin (n + 1)) ⊕ (E × Fin n) → Type
  | .inl _ => Fin n
  | .inr (_, j) => {i : Fin n // i ≠ j}

instance {E : Type*} {n : ℕ} (c : (E × Fin (n + 1)) ⊕ (E × Fin n)) :
    Fintype (AnchorCoordinates n c) := by
  cases c with
  | inl c => exact inferInstanceAs (Fintype (Fin n))
  | inr c => exact inferInstanceAs (Fintype {i : Fin n // i ≠ c.2})

def anchorSelection {E : Type*} {m n : ℕ} (left right : E → Fin m) :
    ∀ c : (E × Fin (n + 1)) ⊕ (E × Fin n), AnchorCoordinates n c ↪ (Fin m × Fin n)
  | .inl (e, k) => cornerEmbedding (left e) (right e) k.val
  | .inr (e, j) => stationaryEmbedding (left e) (right e) j

def anchorForbidden {E : Type*} {n : ℕ} (W B : Set (Fin n → ℝ)) :
    ∀ c : (E × Fin (n + 1)) ⊕ (E × Fin n), Set (AnchorCoordinates n c → ℝ)
  | .inl _ => W
  | .inr (_, j) => badStationary B j

/-- Simultaneously choose all anchors for any finite list of staircase moves.
Every corner avoids W and every entire coordinate step avoids B. The hypotheses
state exactly the density facts still needed from the geometric dimension proof. -/
theorem exists_good_staircase_anchors {E : Type*} [Fintype E] {m n : ℕ}
    (left right : E → Fin m) (W B : Set (Fin n → ℝ))
    (hW : IsClosed W) (hdW : Dense Wᶜ)
    (hdB : ∀ j, Dense (badStationary B j)ᶜ)
    (U : Set ((Fin m × Fin n) → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ W) ∧
      (∀ e (j : Fin n) (t : ℝ), coordinateStep (left e) (right e) j anchors t ∉ B) := by
  classical
  have hc : ∀ c : (E × Fin (n + 1)) ⊕ (E × Fin n), IsClosed (anchorForbidden W B c) := by
    intro c
    cases c with
    | inl c => exact hW
    | inr c => exact isClosed_closure
  have hd : ∀ c : (E × Fin (n + 1)) ⊕ (E × Fin n), Dense (anchorForbidden W B c)ᶜ := by
    intro c
    cases c with
    | inl c => exact hdW
    | inr c => exact hdB c.2
  obtain ⟨anchors, haU, ha⟩ := exists_simultaneously_good_coordinates (AnchorCoordinates n)
    (anchorSelection left right) (anchorForbidden W B) hc hd U hU hne
  refine ⟨anchors, haU, ?_, ?_⟩
  · intro e k
    exact ha (.inl (e, k))
  · intro e j t
    exact coordinate_line_avoids_bad (left e) (right e) j anchors B
      (ha (.inr (e, j))) _

end
end KnotRemanence
