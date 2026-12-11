import PullProfile
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width) {ρ : ℝ}

def moved (ρ u : ℝ) := B.chart (pushed L ρ u,u)

theorem in_box {u : ℝ} (hu : |u| ≤ B.width) : (pushed L ρ u,u) ∈ E.box B.width :=
  ⟨⟨(L.range_bound _).1.le,(L.range_bound _).2.le⟩,abs_le.mp hu⟩

theorem moved_injective {u v : ℝ} (hu : |u| ≤ B.width) (hv : |v| ≤ B.width)
    (h : moved B L ρ u = moved B L ρ v) : u=v :=
  congrArg Prod.snd (B.chart.injOn (B.inside (in_box B L hu)) (B.inside (in_box B L hv)) h)

theorem moved_meets_original (hr : 0<ρ) {u : ℝ} (hu : |u| ≤ B.width) (t : ℝ) :
    moved B L ρ u = S.curve t ↔
      (u=0 ∧ ∃ m : ℤ, t+(m:ℝ)=L.f (1/16)) ∨
      (pushed L ρ u=E.a ∧ ∃ m : ℤ, t+(m:ℝ)=E.remote+u) ∨
      ((u= -(ρ/2) ∨ u=ρ/2) ∧ ∃ m : ℤ, t+(m:ℝ)=E.other+B.k*u) := by
  have per {x : ℝ} (h : ∃ m : ℤ, t+(m:ℝ)=x) : S.curve x=S.curve t := by
    obtain ⟨m,rfl⟩ := h
    simpa using S.periodic.int_mul m t
  constructor
  · intro eq
    rcases B.only _ (in_box B L hu) t eq.symm with ⟨h,p⟩|h|⟨h,p⟩
    · change u=0 at h
      subst u
      exact Or.inl ⟨rfl,by simpa only [pushed_center] using p⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨(pushed_crossings L hr u).mp h,p⟩)
  · rintro (⟨rfl,p⟩|⟨h,p⟩|⟨h,p⟩)
    · unfold moved
      rw [pushed_center,B.axis]; exact per p
    · unfold moved
      rw [h,B.left]; exact per p
    · unfold moved
      rw [(pushed_crossings L hr u).mpr h,B.right]; exact per p
end
end KnotRemanence.Oriented.EdgeStrip.Selected
