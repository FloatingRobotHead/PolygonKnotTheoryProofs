import TrexagonCompat
import MovingFocusHeights
import Mathlib.Topology.Order.ProjIcc

namespace Trefoil.MovingFocus
open Set Metric
open scoped Topology

abbrev HeightSpace := ℝ × ℂ

structure RelativeSlabMotion (lo hi : ℝ) where
  map : Time → HeightSpace ≃ₜ HeightSpace
  continuous_map : Continuous (fun v : Time × HeightSpace => map v.1 v.2)
  continuous_symm : Continuous (fun v : Time × HeightSpace => (map v.1).symm v.2)
  initial : ∀ x, map 0 x = x
  height : ∀ t x, (map t x).1 = x.1
  exterior : ∀ t x, (x.1 ∉ Ioo lo hi ∨ 1 ≤ ‖x.2‖) → map t x = x

def slabPoint (lo hi : ℝ) (z : Time) (x : ℂ) : HeightSpace :=
  (lo + (hi-lo)*(z:ℝ),x)

def returnArc (lo hi : ℝ) (h : C(Time,Time)) (p : C(Time,ℂ))
    (s : Time) : HeightSpace := slabPoint lo hi (h s) (p s)

theorem extend_closed_height_motion
    (H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ)
    (level : ∀ v, (H v).1 = v.1)
    (start : ∀ z x, H ((0,z),x) = ((0,z),x))
    (rim : ∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x))
    (faces : ∀ t x, H ((t,0),x) = ((t,0),x) ∧
      H ((t,1),x) = ((t,1),x))
    {lo hi : ℝ} (gap : lo < hi) :
    ∃ M : RelativeSlabMotion lo hi, ∀ t z x,
      M.map t (slabPoint lo hi z x) =
        slabPoint lo hi z (H ((t,z),x)).2 := by
  let clip : ℝ → Time := projIcc 0 1 zero_le_one
  let normal (z : ℝ) := clip ((z-lo)/(hi-lo))
  have cn : Continuous normal := continuous_projIcc.comp
    ((continuous_id.sub continuous_const).div_const (hi-lo))
  have normal_at (z : Time) : normal (lo+(hi-lo)*(z:ℝ)) = z := by
    dsimp [normal]
    rw [show (lo+(hi-lo)*(z:ℝ)-lo)/(hi-lo) = (z:ℝ) by
      field_simp [(sub_pos.mpr gap).ne'] <;> ring]
    exact projIcc_of_mem _ z.property
  have invlevel (v) : (H.symm v).1 = v.1 := by
    rw [← level (H.symm v), H.apply_symm_apply]
  have forward_inverse (v : Time × Time) (x : ℂ) :
      (H (v,(H.symm (v,x)).2)).2 = x := by
    have eq : (v,(H.symm (v,x)).2) = H.symm (v,x) :=
      Prod.ext (invlevel (v,x)).symm rfl
    rw [eq,H.apply_symm_apply]
  have inverse_forward (v : Time × Time) (x : ℂ) :
      (H.symm (v,(H (v,x)).2)).2 = x := by
    have eq : (v,(H (v,x)).2) = H (v,x) :=
      Prod.ext (level (v,x)).symm rfl
    rw [eq,H.symm_apply_apply]
  let F (t : Time) (x : HeightSpace) : HeightSpace :=
    (x.1,(H ((t,normal x.1),x.2)).2)
  let G (t : Time) (x : HeightSpace) : HeightSpace :=
    (x.1,(H.symm ((t,normal x.1),x.2)).2)
  have cf : Continuous (fun v : Time × HeightSpace => F v.1 v.2) := by
    dsimp [F]
    exact continuous_snd.fst.prodMk
      ((H.continuous.comp ((continuous_fst.prodMk
        (cn.comp continuous_snd.fst)).prodMk continuous_snd.snd)).snd)
  have cg : Continuous (fun v : Time × HeightSpace => G v.1 v.2) := by
    dsimp [G]
    exact continuous_snd.fst.prodMk
      ((H.symm.continuous.comp ((continuous_fst.prodMk
        (cn.comp continuous_snd.fst)).prodMk continuous_snd.snd)).snd)
  let M (t : Time) : HeightSpace ≃ₜ HeightSpace := {
    toFun := F t
    invFun := G t
    left_inv := fun x => Prod.ext rfl (inverse_forward _ _)
    right_inv := fun x => Prod.ext rfl (forward_inverse _ _)
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨⟨M,cf,cg,?_,fun _ _ => rfl,?_⟩,?_⟩
  · intro x
    change (x.1,(H ((0,normal x.1),x.2)).2) = x
    rw [start]
  · intro t x outside
    change (x.1,(H ((t,normal x.1),x.2)).2) = x
    rcases outside with height|radial
    · have sides : x.1 ≤ lo ∨ hi ≤ x.1 := by
        rcases le_or_gt x.1 lo with below|above
        · exact Or.inl below
        · exact Or.inr (le_of_not_gt (fun upper => height ⟨above,upper⟩))
      rcases sides with below|above
      · have e : normal x.1 = 0 := by
          exact projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr below) (sub_pos.mpr gap).le)
        rw [e,(faces t x.2).1]
      · have e : normal x.1 = 1 := by
          apply projIcc_of_right_le
          exact (one_le_div (sub_pos.mpr gap)).mpr (sub_le_sub_right above lo)
        rw [e,(faces t x.2).2]
    · rw [rim _ _ radial]
  · intro t z x
    change (lo+(hi-lo)*(z:ℝ),(H ((t,normal (lo+(hi-lo)*(z:ℝ))),x)).2) = _
    rw [normal_at]
    rfl

theorem relative_monotone_arc_motion
    {lo hi : ℝ} (gap : lo < hi)
    (h k : C(Time,Time)) (p q : C(Time,ℂ))
    (mh : StrictMono h) (mk : StrictMono k)
    (h₀ : h 0=0) (h₁ : h 1=1) (k₀ : k 0=0) (k₁ : k 1=1)
    (p₀ : p 0=q 0) (p₁ : p 1=q 1)
    (inside : ∀ t : Time, t ≠ 0 → t ≠ 1 → ‖p t‖ < 1 ∧ ‖q t‖ < 1) :
    ∃ M : RelativeSlabMotion lo hi,
      M.map 1 '' range (returnArc lo hi h p) = range (returnArc lo hi k q) := by
  obtain ⟨H,level,start,moves,rim,faces⟩ :=
    straighten_monotone_arc h k p q mh mk h₀ h₁ k₀ k₁ p₀ p₁ inside
  obtain ⟨M,agrees⟩ := extend_closed_height_motion H level start rim faces gap
  refine ⟨M,?_⟩
  ext y
  constructor
  · rintro ⟨x,⟨s,rfl⟩,rfl⟩
    obtain ⟨t,he,eq⟩ := moves s
    refine ⟨t,?_⟩
    simp only [returnArc,agrees,eq,Prod.snd]
    rw [he]
  · rintro ⟨t,rfl⟩
    obtain ⟨A,ae⟩ := height_parameter h mh h₀ h₁
    let s := A.symm (k t)
    have hs : h s = k t := (ae s).symm.trans (A.apply_symm_apply _)
    obtain ⟨u,hu,eq⟩ := moves s
    have ut : u=t := mk.injective (hu.trans hs)
    subst u
    refine ⟨returnArc lo hi h p s,⟨s,rfl⟩,?_⟩
    simp only [returnArc,agrees,eq,Prod.snd]
    rw [hs]

structure ReturnedArcData where
  h : C(Time,Time)
  k : C(Time,Time)
  p : C(Time,ℂ)
  q : C(Time,ℂ)
  strict_h : StrictMono h
  strict_k : StrictMono k
  h_zero : h 0 = 0
  h_one : h 1 = 1
  k_zero : k 0 = 0
  k_one : k 1 = 1
  same_zero : p 0 = q 0
  same_one : p 1 = q 1
  interior : ∀ t : Time, t ≠ 0 → t ≠ 1 → ‖p t‖ < 1 ∧ ‖q t‖ < 1

def ReturnedArcData.source (A : ReturnedArcData) (lo hi : ℝ) : Time → HeightSpace :=
  returnArc lo hi A.h A.p

def ReturnedArcData.target (A : ReturnedArcData) (lo hi : ℝ) : Time → HeightSpace :=
  returnArc lo hi A.k A.q

@[simp] theorem ReturnedArcData.source_zero (A : ReturnedArcData) (lo hi : ℝ) :
    A.source lo hi 0 = (lo,A.p 0) := by
  simp [ReturnedArcData.source,returnArc,slabPoint,A.h_zero]

@[simp] theorem ReturnedArcData.source_one (A : ReturnedArcData) (lo hi : ℝ) :
    A.source lo hi 1 = (hi,A.p 1) := by
  simp [ReturnedArcData.source,returnArc,slabPoint,A.h_one]

@[simp] theorem ReturnedArcData.target_zero (A : ReturnedArcData) (lo hi : ℝ) :
    A.target lo hi 0 = (lo,A.q 0) := by
  simp [ReturnedArcData.target,returnArc,slabPoint,A.k_zero]

@[simp] theorem ReturnedArcData.target_one (A : ReturnedArcData) (lo hi : ℝ) :
    A.target lo hi 1 = (hi,A.q 1) := by
  simp [ReturnedArcData.target,returnArc,slabPoint,A.k_one]

theorem ReturnedArcData.source_height (A : ReturnedArcData)
    {lo hi : ℝ} (gap : lo < hi) (s : Time) :
    (A.source lo hi s).1 ∈ Icc lo hi := by
  change lo ≤ lo+(hi-lo)*(A.h s:ℝ) ∧ lo+(hi-lo)*(A.h s:ℝ) ≤ hi
  constructor <;> nlinarith [(A.h s).property.1,(A.h s).property.2]

theorem ReturnedArcData.target_height (A : ReturnedArcData)
    {lo hi : ℝ} (gap : lo < hi) (s : Time) :
    (A.target lo hi s).1 ∈ Icc lo hi := by
  change lo ≤ lo+(hi-lo)*(A.k s:ℝ) ∧ lo+(hi-lo)*(A.k s:ℝ) ≤ hi
  constructor <;> nlinarith [(A.k s).property.1,(A.k s).property.2]

def pairExterior (l₀ r₀ l₁ r₁ : ℝ) : Set HeightSpace :=
  {x | (x.1 ∉ Ioo l₀ r₀ ∧ x.1 ∉ Ioo l₁ r₁) ∨ 1 ≤ ‖x.2‖}

theorem two_return_arcs_relative_motion (A B : ReturnedArcData)
    {l₀ r₀ l₁ r₁ : ℝ} (gap₀ : l₀ < r₀) (gap₁ : l₁ < r₁) (apart : r₀ ≤ l₁) :
    ∃ M : RelativeSlabMotion l₀ r₁,
      (∀ t x, x ∈ pairExterior l₀ r₀ l₁ r₁ → M.map t x = x) ∧
      M.map 1 '' range (A.source l₀ r₀) = range (A.target l₀ r₀) ∧
      M.map 1 '' range (B.source l₁ r₁) = range (B.target l₁ r₁) := by
  obtain ⟨F,first⟩ := relative_monotone_arc_motion gap₀ A.h A.k A.p A.q
    A.strict_h A.strict_k A.h_zero A.h_one A.k_zero A.k_one
    A.same_zero A.same_one A.interior
  obtain ⟨G,second⟩ := relative_monotone_arc_motion gap₁ B.h B.k B.p B.q
    B.strict_h B.strict_k B.h_zero B.h_one B.k_zero B.k_one
    B.same_zero B.same_one B.interior
  change F.map 1 '' range (A.source l₀ r₀) = range (A.target l₀ r₀) at first
  change G.map 1 '' range (B.source l₁ r₁) = range (B.target l₁ r₁) at second
  have fixed (t : Time) (x : HeightSpace) (hx : x ∈ pairExterior l₀ r₀ l₁ r₁) :
      G.map t (F.map t x) = x := by
    rcases hx with disjoint|radial
    · rw [F.exterior t x (Or.inl disjoint.1),G.exterior t x (Or.inl disjoint.2)]
    · rw [F.exterior t x (Or.inr radial),G.exterior t x (Or.inr radial)]
  let M : RelativeSlabMotion l₀ r₁ := {
    map := fun t => (F.map t).trans (G.map t)
    continuous_map := G.continuous_map.comp
      (continuous_fst.prodMk F.continuous_map)
    continuous_symm := F.continuous_symm.comp
      (continuous_fst.prodMk G.continuous_symm)
    initial := fun x => by
      change G.map 0 (F.map 0 x) = x
      rw [F.initial,G.initial]
    height := fun t x => (G.height t (F.map t x)).trans (F.height t x)
    exterior := fun t x hx => fixed t x (by
      rcases hx with out|radial
      · exact Or.inl ⟨fun h => out ⟨h.1,h.2.trans_le (apart.trans gap₁.le)⟩,
          fun h => out ⟨(gap₀.le.trans apart).trans_lt h.1,h.2⟩⟩
      · exact Or.inr radial) }
  refine ⟨M,fixed,?_,?_⟩
  · change ((G.map 1) ∘ (F.map 1)) '' range (A.source l₀ r₀) = _
    rw [image_comp,first]
    have eq : ∀ x ∈ range (A.target l₀ r₀), G.map 1 x = x := by
      rintro x ⟨s,rfl⟩
      apply G.exterior 1 _ (Or.inl ?_)
      intro hit
      exact (not_lt_of_ge ((A.target_height gap₀ s).2.trans apart)) hit.1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [eq y hy] using! hy
    · intro hx
      exact ⟨x,hx,eq x hx⟩
  · change ((G.map 1) ∘ (F.map 1)) '' range (B.source l₁ r₁) = _
    have eq : F.map 1 '' range (B.source l₁ r₁) = range (B.source l₁ r₁) := by
      have pointwise : ∀ x ∈ range (B.source l₁ r₁), F.map 1 x=x := by
        rintro x ⟨s,rfl⟩
        apply F.exterior 1 _ (Or.inl ?_)
        intro hit
        exact (not_lt_of_ge (apart.trans (B.source_height gap₁ s).1)) hit.2
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa only [pointwise y hy] using! hy
      · intro hx
        exact ⟨x,hx,pointwise x hx⟩
    rw [image_comp,eq]
    exact second

private theorem image_union_of_fixed_exterior {X : Type*} (F : X → X)
    {S T E : Set X} (moves : F '' S = T) (fixed : ∀ x ∈ E, F x=x) :
    F '' (S ∪ E) = T ∪ E := by
  rw [image_union,moves]
  have eq : F '' E = E := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [fixed y hy] using! hy
    · intro hx
      exact ⟨x,hx,fixed x hx⟩
  rw [eq]

theorem two_return_arcs_with_exterior (A B : ReturnedArcData)
    {l₀ r₀ l₁ r₁ : ℝ} (gap₀ : l₀ < r₀) (gap₁ : l₁ < r₁) (apart : r₀ ≤ l₁)
    (E₀ E₁ : Set HeightSpace)
    (outside₀ : E₀ ⊆ pairExterior l₀ r₀ l₁ r₁)
    (outside₁ : E₁ ⊆ pairExterior l₀ r₀ l₁ r₁) :
    ∃ M : RelativeSlabMotion l₀ r₁,
      (∀ t x, x ∈ pairExterior l₀ r₀ l₁ r₁ → M.map t x=x) ∧
      (∀ t,
        M.map t (A.source l₀ r₀ 0) = A.target l₀ r₀ 0 ∧
        M.map t (A.source l₀ r₀ 1) = A.target l₀ r₀ 1 ∧
        M.map t (B.source l₁ r₁ 0) = B.target l₁ r₁ 0 ∧
        M.map t (B.source l₁ r₁ 1) = B.target l₁ r₁ 1) ∧
      M.map 1 '' (range (A.source l₀ r₀) ∪ E₀) =
        range (A.target l₀ r₀) ∪ E₀ ∧
      M.map 1 '' (range (B.source l₁ r₁) ∪ E₁) =
        range (B.target l₁ r₁) ∪ E₁ := by
  obtain ⟨M,fixed,first,second⟩ := two_return_arcs_relative_motion A B gap₀ gap₁ apart
  have boundary (x : ℂ) :
      (l₀,x) ∈ pairExterior l₀ r₀ l₁ r₁ ∧
      (r₀,x) ∈ pairExterior l₀ r₀ l₁ r₁ ∧
      (l₁,x) ∈ pairExterior l₀ r₀ l₁ r₁ ∧
      (r₁,x) ∈ pairExterior l₀ r₀ l₁ r₁ := by
    refine ⟨Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩⟩
    all_goals intro hit; dsimp only at hit; nlinarith [hit.1,hit.2]
  refine ⟨M,fixed,?_,
    image_union_of_fixed_exterior (M.map 1) first (fun x hx => fixed 1 x (outside₀ hx)),
    image_union_of_fixed_exterior (M.map 1) second (fun x hx => fixed 1 x (outside₁ hx))⟩
  intro t
  constructor
  · rw [A.source_zero,A.target_zero,fixed t _ (boundary _).1,A.same_zero]
  constructor
  · rw [A.source_one,A.target_one,fixed t _ (boundary _).2.1,A.same_one]
  constructor
  · rw [B.source_zero,B.target_zero,fixed t _ (boundary _).2.2.1,B.same_zero]
  · rw [B.source_one,B.target_one,fixed t _ (boundary _).2.2.2,B.same_one]

end Trefoil.MovingFocus
