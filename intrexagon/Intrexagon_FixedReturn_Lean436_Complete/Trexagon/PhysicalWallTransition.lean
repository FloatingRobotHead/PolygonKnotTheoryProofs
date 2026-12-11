import TrexagonCompat
import PhysicalWallClearance

namespace Trefoil.PhysicalWall
open Set Filter Metric
open scoped Topology RealInnerProductSpace

theorem exposed_no_tangent_secant {K : AnalyticKnot} {a s : ℝ} (ex : Exposed K a)
    (distinct : K.curve s ≠ K.curve a) (k : ℝ) :
    K.curve s ≠ K.curve a + k • deriv K.curve a := by
  obtain ⟨n,perp,strict⟩ := ex
  intro e
  have h := strict s distinct
  rw [e, inner_add_right, real_inner_smul_right, perp, mul_zero, add_zero] at h
  exact lt_irrefl _ h

def Inverted (f : ℝ → Space) (d : Space) : Prop :=
  ∃ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1, ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1,
    f u=x • d ∧ f v=y • d ∧ x<y ∧ v<u

private theorem inverted_of_unaligned {f : ℝ → Space} {d : Space} (dn : d≠0)
    (unordered : ¬ Aligned f d) : Inverted f d := by
  unfold Aligned at unordered
  push_neg at unordered
  obtain ⟨u,hu,v,hv,x,hx,y,hy,e,h,lt,le⟩ := unordered
  refine ⟨u,hu,v,hv,x,hx,y,hy,e,h,lt,lt_of_le_of_ne le ?_⟩
  rintro rfl
  exact lt.ne (smul_left_injective ℝ dn (e.symm.trans h))

theorem original_cut {K : AnalyticKnot} {a t : ℝ} (at' : a<t) (cut : contact K a t) :
    ∃ u ∈ Ioo (0:ℝ) 1, ∃ p ∈ Ioo (0:ℝ) 1,
      source K a t u=p • axis K a t := by
  obtain ⟨s,hs,x,hx,eq⟩ := cut
  let u := (t-s)/(t-a)
  have dp := sub_pos.mpr at'
  have pu : u∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hs.2) dp,
    (div_lt_one dp).mpr (by linarith [hs.1])⟩
  have n : (1-u)*t+u*a=s := by dsimp [u]; field_simp [dp.ne'] <;> ring
  refine ⟨u,pu,1-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
  unfold source axis
  rw [n,eq]
  unfold edge; module

theorem knotted_physical_wall (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ l t r : ℝ,
      a<l ∧ l<t ∧ t<r ∧ r<a+1 ∧ contact K a t ∧
      (∀ b ∈ Ico l t, ¬contact K a b ∧ IsUnknot (shortcut K a b)) ∧
      (∀ b ∈ Ioc t r, ¬contact K a b ∧ ¬IsUnknot (shortcut K a b) ∧
        AmbientIsotopic (shortcut K a r) (shortcut K a b)) ∧
      (∀ k : ℝ, K.curve t≠K.curve a+k • deriv K.curve a) ∧
      (∃ u ∈ Ioo (0:ℝ) 1, ∃ p ∈ Ioo (0:ℝ) 1, source K a t u=p • axis K a t) ∧
      (Inverted (source K a t) (axis K a t) ∨
       ∀ u ∈ Ioo (0:ℝ) 1, ∀ p ∈ Ioo (0:ℝ) 1, source K a t u=p • axis K a t →
        ∃ eps>0, ∀ c : Space, ‖c‖≤eps →
        Disjoint (sweep c (cthickening eps (leftLoop (source K a t) (axis K a t) u p)))
                 (cthickening eps (sites K a t (Ioc p 1))) ∧
        Disjoint (sweep c (cthickening eps (sites K a t (Ico 0 p))))
                 (cthickening eps (rightLoop (source K a t) (axis K a t) u p))) := by
  obtain ⟨a,ha,out,ex,l,t,r,al,lt,tr,ra,hit,yes,no⟩ :=
    knotted_has_physical_transition K knotted skip small
  have turn : t∈Ioo a (a+1) := ⟨al.trans lt,tr.trans ra⟩
  have ne := Cap.distinct_anchor K ha turn
  refine ⟨a,ha,out,ex,l,t,r,al,lt,tr,ra,hit,yes,no,exposed_no_tangent_secant ex ne,
    original_cut turn.1 hit,?_⟩
  by_cases h : Aligned (source K a t) (axis K a t)
  · right; intro u hu p hp atCut
    exact protected_spectators K ha turn ex h (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hp) atCut
  · left
    apply inverted_of_unaligned _ h
    exact sub_ne_zero.mpr ne.symm
end Trefoil.PhysicalWall
