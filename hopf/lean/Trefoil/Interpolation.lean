import TrexagonCompat
import Trefoil.Polygon
import Mathlib.Topology.MetricSpace.Lipschitz

namespace Trefoil.Interpolation
open Set Trefoil.Cone
open scoped NNReal

abbrev Form := (Space →L[ℝ] ℝ) × ℝ
private def eval (L : Form) (x : Space) := L.1 x + L.2

private theorem eval_edge (L : Form) (a b : Space) (s : ℝ) :
    eval L (edge a b s) = (1-s)*eval L a+s*eval L b := by
  simp [eval,edge]; ring

private theorem eval_lipschitz (L : Form) : LipschitzWith ‖L.1‖₊ (eval L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [eval,Real.dist_eq] using! L.1.lipschitz.dist_le_mul x y

private noncomputable def normal (a b c : Point) : Space →L[ℝ] ℝ :=
  let u := b-a
  let v := c-a
  (u.2.1*v.2.2-u.2.2*v.2.1) • EuclideanSpace.proj 0 +
    (u.2.2*v.1-u.1*v.2.2) • EuclideanSpace.proj 1 +
    (u.1*v.2.1-u.2.1*v.1) • EuclideanSpace.proj 2

private noncomputable def opp (a b c d : Point) : Form :=
  let L := (orient b c d a)⁻¹ • normal b c d
  (L,-L (toSpace b))

private theorem opp_value (a b c d x : Point) :
    eval (opp a b c d) (toSpace x) = orient b c d x / orient b c d a := by
  simp only [eval,opp,ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← sub_eq_add_neg, ← mul_sub, div_eq_inv_mul]
  congr 1
  simp [normal,orient,toSpace,EuclideanSpace.proj]
  ring

private theorem cycle (a b c d : Point) : orient b c d a = -(orient a b c d) := by
  simp [orient]; ring

private theorem cardinal_four (a b c d : Point) (vol : orient a b c d ≠ 0) (i : Fin 4) :
    ∃ L : Form, ∀ j : Fin 4, eval L (toSpace (![a,b,c,d] j)) = if i=j then 1 else 0 := by
  have h₁ : orient b c d a ≠ 0 := by rw [cycle]; exact neg_ne_zero.mpr vol
  have h₂ : orient c d a b ≠ 0 := by rw [cycle]; exact neg_ne_zero.mpr h₁
  have h₃ : orient d a b c ≠ 0 := by rw [cycle]; exact neg_ne_zero.mpr h₂
  have zero₁ (u v w : Point) : orient u v w u = 0 := by simp [orient]
  have zero₂ (u v w : Point) : orient u v w v = 0 := by simp [orient]; ring
  have zero₃ (u v w : Point) : orient u v w w = 0 := by simp [orient]; ring
  fin_cases i
  · refine ⟨opp a b c d,?_⟩
    intro j; fin_cases j <;> simp [opp_value,zero₁,zero₂,zero₃,h₁]
  · refine ⟨opp b c d a,?_⟩
    intro j; fin_cases j <;> simp [opp_value,zero₁,zero₂,zero₃,h₂]
  · refine ⟨opp c d a b,?_⟩
    intro j; fin_cases j <;> simp [opp_value,zero₁,zero₂,zero₃,h₃]
  · refine ⟨opp d a b c,?_⟩
    intro j; fin_cases j <;> simp [opp_value,zero₁,zero₂,zero₃,vol]

private theorem pair_cover {v : Fin 6 → Point} (g : GeneralPosition v) (i j : Fin 6) :
    ∃ k : Fin 4 → Fin 6, Function.Injective k ∧
      orient (v (k 0)) (v (k 1)) (v (k 2)) (v (k 3)) ≠ 0 ∧
      ∀ z ∈ ([i,i+1,j,j+1] : List (Fin 6)), z ∈ range k := by
  fin_cases i <;> fin_cases j
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,3,4], by decide, g.h0134, by decide⟩
  · exact ⟨![0,1,4,5], by decide, g.h0145, by decide⟩
  · exact ⟨![0,1,2,5], by decide, g.h0125, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![1,2,3,4], by decide, g.h1234, by decide⟩
  · exact ⟨![1,2,4,5], by decide, g.h1245, by decide⟩
  · exact ⟨![0,1,2,5], by decide, g.h0125, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,1,2,3], by decide, g.h0123, by decide⟩
  · exact ⟨![0,2,3,4], by decide, g.h0234, by decide⟩
  · exact ⟨![2,3,4,5], by decide, g.h2345, by decide⟩
  · exact ⟨![0,2,3,5], by decide, g.h0235, by decide⟩
  · exact ⟨![0,1,3,4], by decide, g.h0134, by decide⟩
  · exact ⟨![1,2,3,4], by decide, g.h1234, by decide⟩
  · exact ⟨![0,2,3,4], by decide, g.h0234, by decide⟩
  · exact ⟨![0,1,3,4], by decide, g.h0134, by decide⟩
  · exact ⟨![0,3,4,5], by decide, g.h0345, by decide⟩
  · exact ⟨![0,3,4,5], by decide, g.h0345, by decide⟩
  · exact ⟨![0,1,4,5], by decide, g.h0145, by decide⟩
  · exact ⟨![1,2,4,5], by decide, g.h1245, by decide⟩
  · exact ⟨![2,3,4,5], by decide, g.h2345, by decide⟩
  · exact ⟨![0,3,4,5], by decide, g.h0345, by decide⟩
  · exact ⟨![0,1,4,5], by decide, g.h0145, by decide⟩
  · exact ⟨![0,1,4,5], by decide, g.h0145, by decide⟩
  · exact ⟨![0,1,2,5], by decide, g.h0125, by decide⟩
  · exact ⟨![0,1,2,5], by decide, g.h0125, by decide⟩
  · exact ⟨![0,2,3,5], by decide, g.h0235, by decide⟩
  · exact ⟨![0,3,4,5], by decide, g.h0345, by decide⟩
  · exact ⟨![0,1,4,5], by decide, g.h0145, by decide⟩
  · exact ⟨![0,1,2,5], by decide, g.h0125, by decide⟩

def indicator (a z : Fin 6) : ℝ := if a=z then 1 else 0

private theorem interpolate_pair {v : Fin 6 → Point} (g : GeneralPosition v) (a i j : Fin 6) :
    ∃ L : Form, ∀ z ∈ ([i,i+1,j,j+1] : List (Fin 6)),
      eval L (toSpace (v z)) = indicator a z := by
  classical
  obtain ⟨k,ki,hk,cover⟩ := pair_cover g i j
  by_cases h : a ∈ range k
  · obtain ⟨r,rfl⟩ := h
    obtain ⟨L,hL⟩ := cardinal_four _ _ _ _ hk r
    refine ⟨L,?_⟩
    intro z hz
    obtain ⟨s,rfl⟩ := cover z hz
    have e : (![v (k 0),v (k 1),v (k 2),v (k 3)] : Fin 4 → Point) s = v (k s) := by
      fin_cases s <;> rfl
    simpa only [e,indicator,ki.eq_iff] using! hL s
  · refine ⟨(0,0),?_⟩
    intro z hz
    have ne : a ≠ z := fun eq => h (eq ▸ cover z hz)
    simp [eval,indicator,ne]

set_option maxHeartbeats 800000 in

theorem vertex_weight {v : Fin 6 → Point} (g : GeneralPosition v) (a : Fin 6) :
    ∃ (C : ℝ≥0) (w : Space → ℝ), LipschitzWith C w ∧ ∀ (i : Fin 6) (s : Ico (0:ℝ) 1),
      w (polygonMap (toSpace ∘ v) (i,s)) =
        (1-s.val)*indicator a i + s.val*indicator a (i+1) := by
  classical
  let P := polygonMap (toSpace ∘ v)
  let S := range P
  let u (x : Space) := if hx : x ∈ S then
    let q := hx.choose
    (1-q.2.val)*indicator a q.1 + q.2.val*indicator a (q.1+1) else 0
  have values (i : Fin 6) (s : Ico (0:ℝ) 1) : u (P (i,s)) =
      (1-s.val)*indicator a i + s.val*indicator a (i+1) := by
    have h : P (i,s) ∈ S := ⟨(i,s),rfl⟩
    have eq : h.choose = (i,s) := g.embedded h.choose_spec
    simp [u,h,eq]
  choose L fit using interpolate_pair g a
  let C : ℝ≥0 := Finset.univ.sup fun ij : Fin 6 × Fin 6 => ‖(L ij.1 ij.2).1‖₊
  have bound : LipschitzOnWith C u S := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨⟨i,s⟩,rfl⟩ _ ⟨⟨j,t⟩,rfl⟩
    let l := L i j
    have he (k : Fin 6) (r : Ico (0:ℝ) 1) (h : k = i ∨ k = j) :
        u (P (k,r)) = eval l (P (k,r)) := by
      rw [values]
      change _ = eval l (edge _ _ _)
      rw [eval_edge]
      dsimp only [Function.comp_apply, l]
      have hk : k ∈ ([i, i+1, j, j+1] : List (Fin 6)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      have hk1 : k+1 ∈ ([i, i+1, j, j+1] : List (Fin 6)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases h with h | h
        · exact Or.inr (Or.inl (congrArg (fun z : Fin 6 => z+1) h))
        · exact Or.inr (Or.inr (Or.inr (congrArg (fun z : Fin 6 => z+1) h)))
      rw [fit i j k hk, fit i j (k+1) hk1]
    rw [he i s (Or.inl rfl), he j t (Or.inr rfl)]
    have leC : ‖l.1‖₊ ≤ C := Finset.le_sup (b := (i,j)) (f := fun ij : Fin 6 × Fin 6 => ‖(L ij.1 ij.2).1‖₊)
      (Finset.mem_univ (i,j))
    exact ((eval_lipschitz l).weaken leC).dist_le_mul _ _
  obtain ⟨w,hw,agree⟩ := bound.extend_real
  exact ⟨C,w,hw,fun i s => (agree (show P (i,s) ∈ S from ⟨_,rfl⟩)).symm.trans (values i s)⟩

end Trefoil.Interpolation
