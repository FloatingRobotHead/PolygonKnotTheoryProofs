import TrexagonCompat
import Trefoil.Statement
import Mathlib.Topology.Instances.AddCircle.Real

namespace Trefoil.Manuscript
open Set Topology

abbrev SourceCircle := AddCircle (1 : ℝ)

private theorem lift_range (γ : SourceCircle → Space) :
    range (fun x : ℝ => γ (x : SourceCircle)) = range γ := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(x : SourceCircle),rfl⟩
  · rintro ⟨x,rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | _ r => exact ⟨r,rfl⟩

theorem sourceCircle_embedding (K : AnalyticKnot) :
    IsEmbedding (K.periodic.lift : SourceCircle → Space) := by
  have cont : Continuous (K.periodic.lift : SourceCircle → Space) :=
    continuous_coinduced_dom.mpr ((K.analytic.contDiff (n := 1)).continuous)
  apply (cont.isClosedEmbedding ?_).isEmbedding
  intro x y eq
  let e := AddCircle.equivIco (1 : ℝ) 0
  apply e.injective
  apply Subtype.ext
  apply K.embedded (by simpa using! (e x).property) (by simpa using! (e y).property)
  change K.periodic.lift (e.symm (e x)) = K.periodic.lift (e.symm (e y))
  simpa using! eq

def CircleClaim : Prop :=
  ∀ γ : SourceCircle → Space, IsEmbedding γ →
    AnalyticOnNhd ℝ (fun r : ℝ => γ (r : SourceCircle)) univ →
    (∀ r, deriv (fun s : ℝ => γ (s : SourceCircle)) r ≠ 0) →
    ¬ IsUnknot (range γ) →
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      let p := polygonMap (fun i => γ ((t i : ℝ) : SourceCircle))
      Function.Injective p ∧ ∃ m : Bool, AmbientIsotopic (range p) (torusTrefoil m)

theorem mainClaim_iff_circleClaim : MainClaim ↔ CircleClaim := by
  constructor
  · intro main γ emb analytic regular knotted
    let K : AnalyticKnot := {
      curve := fun x => γ (x : SourceCircle)
      periodic := fun x => congrArg γ (AddCircle.coe_add_period (1 : ℝ) x)
      analytic := analytic
      regular := regular
      embedded := by
        intro x hx y hy h
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (1 : ℝ))
          (by simpa using! hx) (by simpa using! hy)).mp (emb.injective h) }
    apply main K
    change ¬ IsUnknot (range (fun x : ℝ => γ (x : SourceCircle)))
    rwa [lift_range]
  · intro main K knotted
    apply main (K.periodic.lift : SourceCircle → Space) (sourceCircle_embedding K)
        K.analytic K.regular
    rw [← lift_range]
    exact knotted

abbrev PolygonCircle := AddCircle (6 : ℝ)

local instance : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩

private noncomputable def clamp (z : ℝ) : ℝ := min 1 (max 0 z)

private noncomputable def weight (j : ℕ) (x : ℝ) := clamp (x - j)

private noncomputable def interpolant (v : Fin 6 → Space) (x : ℝ) : Space :=
  v 0 + weight 0 x • (v 1 - v 0) + weight 1 x • (v 2 - v 1)
    + weight 2 x • (v 3 - v 2) + weight 3 x • (v 4 - v 3)
    + weight 4 x • (v 5 - v 4) + weight 5 x • (v 0 - v 5)

private theorem clamp_before {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  simp [clamp, max_eq_left h]
private theorem clamp_at {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : clamp x = x := by
  simp [clamp, max_eq_right h, min_eq_right h']
private theorem clamp_after {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  simp [clamp, max_eq_right (le_trans zero_le_one h), min_eq_left h]

private theorem weight_piece (i j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    weight j ((i : ℝ) + s) = if j < i then 1 else if i < j then 0 else s := by
  unfold weight
  split_ifs with lower upper
  · apply clamp_after
    have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt lower
    linarith
  · apply clamp_before
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt upper
    linarith
  · have eq : i=j := by omega
    subst j
    rw [add_sub_cancel_left]
    exact clamp_at hs hs'

private theorem translate_edge (a b : Space) (s : ℝ) :
    a + s • (b-a) = (1-s) • a + s • b := by module

private theorem interpolant_piece (v : Fin 6 → Space) (i : Fin 6)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    interpolant v ((i.val : ℝ) + s) = edge (v i) (v (i+1)) s := by
  simp only [interpolant,weight_piece _ _ hs hs',edge]
  fin_cases i <;> norm_num [Fin.reduceFinMk,Fin.reduceAdd] <;> exact translate_edge _ _ s

private theorem interpolant_closed (v : Fin 6 → Space) : interpolant v 0 = interpolant v 6 := by
  norm_num [interpolant,weight,clamp]

noncomputable def polygonCircleMap (v : Fin 6 → Space) : PolygonCircle → Space :=
  AddCircle.liftIco 6 0 (interpolant v)

private theorem continuous_polygonCircleMap (v : Fin 6 → Space) : Continuous (polygonCircleMap v) := by
  apply AddCircle.liftIco_zero_continuous (interpolant_closed v)
  unfold interpolant weight clamp
  fun_prop

private def edgeTime (a : Fin 6 × Ico (0:ℝ) 1) : PolygonCircle :=
  (((a.1.val : ℝ) + a.2.val : ℝ) : PolygonCircle)

theorem polygonCircleMap_edge (v : Fin 6 → Space) (a : Fin 6 × Ico (0:ℝ) 1) :
    polygonCircleMap v (edgeTime a) = polygonMap v a := by
  unfold polygonCircleMap edgeTime
  apply Eq.trans (AddCircle.liftIco_zero_coe_apply ?_)
  · exact interpolant_piece v a.1 a.2.property.1 a.2.property.2.le
  · constructor
    · exact add_nonneg (Nat.cast_nonneg _) a.2.property.1
    · have hval : a.1.val ≤ 5 := by omega
      have h : (a.1.val : ℝ) ≤ 5 := by exact_mod_cast hval
      linarith [a.2.property.2]

private theorem edgeTime_surjective : Function.Surjective edgeTime := by
  intro z
  let e := AddCircle.equivIco (6 : ℝ) 0
  let x : ℝ := (e z).val
  have hx : x ∈ Ico (0 : ℝ) 6 := by simpa [x,e] using! (e z).property
  have hi : ⌊x⌋₊ < 6 := (Nat.floor_lt hx.1).2 (by norm_num; exact hx.2)
  let i : Fin 6 := ⟨⌊x⌋₊, hi⟩
  let s : Ico (0 : ℝ) 1 := ⟨x - ⌊x⌋₊,sub_nonneg.mpr (Nat.floor_le hx.1),
    by linarith [Nat.lt_floor_add_one x]⟩
  refine ⟨(i,s), ?_⟩
  change (((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊) : ℝ) : PolygonCircle) = z
  rw [add_sub_cancel]
  exact e.symm_apply_apply z

theorem polygonCircle_embedding {v : Fin 6 → Space} (h : Function.Injective (polygonMap v)) :
    IsEmbedding (polygonCircleMap v) ∧ range (polygonCircleMap v) = range (polygonMap v) := by
  constructor
  · apply ((continuous_polygonCircleMap v).isClosedEmbedding ?_).isEmbedding
    intro x y eq
    obtain ⟨a,rfl⟩ := edgeTime_surjective x
    obtain ⟨b,rfl⟩ := edgeTime_surjective y
    rw [polygonCircleMap_edge, polygonCircleMap_edge] at eq
    exact congrArg edgeTime (h eq)
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨a,rfl⟩ := edgeTime_surjective z
      exact ⟨a,(polygonCircleMap_edge v a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨edgeTime a,polygonCircleMap_edge v a⟩

private theorem edgeTime_injective : Function.Injective edgeTime := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have mem (k : Fin 6) (u : Ico (0 : ℝ) 1) :
      (k.val : ℝ) + u.val ∈ Ico (0 : ℝ) (0 + 6) := by
    have hk : k.val ≤ 5 := by omega
    have hk' : (k.val : ℝ) ≤ 5 := by exact_mod_cast hk
    exact ⟨add_nonneg (Nat.cast_nonneg _) u.property.1, by linarith [u.property.2]⟩
  have eq' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (6 : ℝ)) (mem i s) (mem j t)).1 eq
  have floor (k : Fin 6) (u : Ico (0 : ℝ) 1) : ⌊(k.val : ℝ) + u.val⌋₊ = k.val :=
    (Nat.floor_eq_iff (mem k u).1).2 ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  have hi : i = j := Fin.ext (by rw [← floor i s, eq', floor j t])
  subst j
  have hs : s = t := Subtype.ext (add_left_cancel eq')
  subst t
  rfl

theorem hasTrefoilHexagon_iff_polygonCircle (K : AnalyticKnot) :
    HasTrefoilHexagon K ↔
      ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
        let p := polygonCircleMap (K.curve ∘ t)
        IsEmbedding p ∧ ∃ m : Bool, AmbientIsotopic (range p) (torusTrefoil m) := by
  constructor
  · rintro ⟨t, ht, hm, hi, m, iso⟩
    obtain ⟨emb, heq⟩ := polygonCircle_embedding hi
    exact ⟨t,ht,hm,emb,m,heq.symm ▸ iso⟩
  · rintro ⟨t, ht, hm, emb, m, iso⟩
    have hi : Function.Injective (polygonMap (K.curve ∘ t)) := by
      intro a b h
      apply edgeTime_injective
      apply emb.injective
      simpa only [polygonCircleMap_edge] using! h
    obtain ⟨_, heq⟩ := polygonCircle_embedding hi
    exact ⟨t,ht,hm,hi,m,heq ▸ iso⟩

theorem polygonCircleMap_on_closed_edge (v : Fin 6 → Space) (i : Fin 6) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonCircleMap v (((i.val : ℝ) + s : ℝ) : PolygonCircle) =
      edge (v i) (v (i+1)) s := by
  have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  by_cases h : (i.val : ℝ) + s < 6
  · rw [polygonCircleMap,AddCircle.liftIco_zero_coe_apply ⟨add_nonneg (Nat.cast_nonneg _) hs.1,h⟩]
    exact interpolant_piece v i hs.1 hs.2
  · have eq : (i.val : ℝ) + s = 6 := by linarith [hs.2]
    rw [← interpolant_piece v i hs.1 hs.2,eq,AddCircle.coe_period]
    change AddCircle.liftIco (6 : ℝ) 0 (interpolant v) ((0 : ℝ) : PolygonCircle) = _
    rw [AddCircle.liftIco_zero_coe_apply (by constructor <;> norm_num : (0 : ℝ) ∈ Ico 0 6)]
    exact interpolant_closed v

theorem six_vertices_distinct {γ : SourceCircle → Space} (hg : IsEmbedding γ)
    {t : Fin 6 → ℝ} (ht : StrictMono t) (hm : ∀ i, t i ∈ Ico 0 1) :
    Function.Injective (fun i => γ ((t i : ℝ) : SourceCircle)) := by
  intro i j eq
  apply ht.injective
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using! hm i) (by simpa using! hm j)).1 (hg.injective eq)

def ManuscriptClaim : Prop :=
  ∀ γ : SourceCircle → Space, IsEmbedding γ →
    AnalyticOnNhd ℝ (fun r : ℝ => γ (r : SourceCircle)) univ →
    (∀ r, deriv (fun s : ℝ => γ (s : SourceCircle)) r ≠ 0) →
    ¬ IsUnknot (range γ) →
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      let v := fun i => γ ((t i : ℝ) : SourceCircle)
      let p := polygonCircleMap v
      Function.Injective v ∧ IsEmbedding p ∧ ∃ m : Bool, AmbientIsotopic (range p) (torusTrefoil m)

theorem mainClaim_iff_manuscriptClaim : MainClaim ↔ ManuscriptClaim := by
  rw [mainClaim_iff_circleClaim]
  constructor
  · intro H γ emb analytic regular knotted
    obtain ⟨t,ht,hm,hi,m,iso⟩ := H γ emb analytic regular knotted
    obtain ⟨poly,heq⟩ := polygonCircle_embedding hi
    exact ⟨t,ht,hm,six_vertices_distinct emb ht hm,poly,m,heq.symm ▸ iso⟩
  · intro H γ emb analytic regular knotted
    obtain ⟨t,ht,hm,_,poly,m,iso⟩ := H γ emb analytic regular knotted
    have hi : Function.Injective (polygonMap (fun i => γ ((t i : ℝ) : SourceCircle))) := by
      intro a b h
      apply edgeTime_injective
      apply poly.injective
      simpa only [polygonCircleMap_edge] using! h
    obtain ⟨_,heq⟩ := polygonCircle_embedding hi
    exact ⟨t,ht,hm,hi,m,heq ▸ iso⟩

end Trefoil.Manuscript
