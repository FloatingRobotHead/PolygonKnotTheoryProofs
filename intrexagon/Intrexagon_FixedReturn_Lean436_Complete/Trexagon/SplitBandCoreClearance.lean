import TrexagonCompat
import TransferProgress

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section
open private third_point_off_secant from TransferGeometry

private theorem core_pullback {A B P : Space} {r t : ℝ} (nonzero : r≠0)
    (e : edge A P r=edge A B t) : P=edge A B (t/r) := by
  have linear : r • (P-A)=t • (B-A) := by
    calc _ = edge A P r - A := by unfold edge; module
         _ = edge A B t - A := by rw [e]
         _ = _ := by unfold edge; module
  calc
    P=A+r⁻¹ • (r • (P-A)) := by rw [smul_smul,inv_mul_cancel₀ nonzero,one_smul]; abel
    _=A+r⁻¹ • (t • (B-A)) := by rw [linear]
    _=edge A B (t/r) := by unfold edge; simp only [smul_smul,div_eq_inv_mul]; module

private theorem core_point_ne {A B : Space} (ne : B ≠ A) {t : ℝ} (tz : t≠0) :
    edge A B t ≠ A := by
  intro e
  have lin : t • (B-A)=0 := by
    calc _=edge A B t-A := by unfold edge; module
         _=0 := by rw [e,sub_self]
  exact ne (sub_eq_zero.mp ((smul_eq_zero.mp lin).resolve_left tz))

theorem PrivateCut.core_line_meets_ends {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (C : PrivateCut K a l r b G) (t : ℝ) :
    (edge (K.curve a) (K.curve b) t ∈ closedArc K a l → t=0) ∧
    (edge (K.curve a) (K.curve b) t ∈ closedArc K r b → t=1) := by
  obtain ⟨al,lr,rb,span⟩ := C.order
  obtain ⟨ha,hl,hr,hb⟩ := C.hits
  have ba := curve_distinct_short K (al.trans (lr.trans rb)) span
  have forbidden (s : ℝ) (sa : K.curve s≠K.curve a) (sb : K.curve s≠K.curve b) (k : ℝ) :=
    third_point_off_secant G ha hb ba sa sb k
  have rev (k : ℝ) : edge (K.curve b) (K.curve a) k=edge (K.curve a) (K.curve b) (1-k) := by unfold edge; module
  constructor
  · intro member
    by_contra nt
    have na := core_point_ne ba nt
    rcases member with ⟨s,hs,hit⟩|⟨u,hu,hit⟩
    · have ne : K.curve s≠K.curve a := fun h => na (hit.symm.trans h)
      exact forbidden s ne (curve_distinct_short K (by linarith [hs.2] : s<b) (by linarith [hs.1])).symm t hit
    · have flip : edge (K.curve a) (K.curve l) (1-u)=edge (K.curve l) (K.curve a) u := by unfold edge; module
      by_cases h : 1-u=0
      · rw [←flip,h] at hit; exact na (by simpa [edge] using! hit.symm)
      · exact forbidden l (curve_distinct_short K al (by linarith))
          (curve_distinct_short K (lr.trans rb) (by linarith)).symm _ (core_pullback h (flip.trans hit))
  · intro member
    by_contra nt
    have nz : 1-t ≠ 0 := by intro E; apply nt; linarith
    have repr : edge (K.curve a) (K.curve b) t = edge (K.curve b) (K.curve a) (1-t) := by unfold edge; module
    have nb : edge (K.curve a) (K.curve b) t ≠ K.curve b := repr ▸ core_point_ne ba.symm nz
    rcases member with ⟨s,hs,hit⟩|⟨u,_,hit⟩
    · exact forbidden s (curve_distinct_short K (by linarith [hs.1] : a<s) (by linarith [hs.2]))
        (fun h => nb (hit.symm.trans h)) t hit
    · by_cases h : u=0
      · subst u; exact nb (by simpa [edge] using! hit.symm)
      · have bad := core_pullback h (hit.trans repr)
        exact forbidden r (curve_distinct_short K (al.trans lr) (by linarith))
          (curve_distinct_short K rb (by linarith)).symm _ (bad.trans (rev _))

theorem PrivateCut.core_clear_of_contraction {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (C : PrivateCut K a l r b G) (z : Space) (hz : z∈closedArc K a l) (k t : ℝ)
    (same : edge (K.curve a) z k = edge (K.curve a) (K.curve b) t) : t=0 := by
  obtain ⟨al,lr,rb,span⟩ := C.order
  have ne := curve_distinct_short K (al.trans (lr.trans rb)) span
  by_cases h : k=0
  · subst k; by_contra n; exact core_point_ne ne n (by simpa [edge] using! same.symm)
  · have pre := core_pullback h same
    have e := (C.core_line_meets_ends (t/k)).1 (pre ▸ hz)
    exact (div_eq_zero_iff.mp e).resolve_right h

end
end Trefoil.OneHole.Extraction
