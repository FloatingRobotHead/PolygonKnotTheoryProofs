import GlobalPullShadow
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

/-- Equality of traversal times modulo the period. -/
def TimeEq (s t : ℝ) := ∃ m : ℤ, s+(m:ℝ)=t

theorem timeEq_iff_clock (r s t : ℝ) : TimeEq s t ↔ clock r s=clock r t := by
  simp only [clock,sub_left_inj,Int.fract_eq_fract,TimeEq]
  constructor <;> rintro ⟨m,h⟩ <;> refine ⟨-m,?_⟩ <;> push_cast <;> linarith

theorem timeEq_clock (r t : ℝ) : TimeEq t (r+clock r t) := by
  refine ⟨-⌊t-r+1/2⌋,?_⟩
  unfold clock Int.fract
  push_cast; ring

theorem timeEq_same {s t : ℝ} (hs : s∈Ico (0:ℝ) 1) (ht : t∈Ico (0:ℝ) 1) (e : TimeEq s t) : s=t := by
  obtain ⟨m,h⟩ := e
  have l : (-1:ℝ) < m := by linarith [hs.2,ht.1]
  have u : (m:ℝ) < 1 := by linarith [ht.2,hs.1]
  have l' : (-1:ℤ)<m := by exact_mod_cast l
  have u' : m<(1:ℤ) := by exact_mod_cast u
  have z : m=0 := by omega
  simpa [z] using h

theorem timeEq_apply {α : Type*} {f : ℝ → α} (p : Function.Periodic f 1) {s t : ℝ} :
    TimeEq s t → f s=f t := by
  rintro ⟨m,rfl⟩
  simpa using (p.int_mul m s).symm

theorem original_clock (t : ℝ) : S.curve t = B.chart (E.a,clock E.remote t) :=
  (timeEq_apply S.periodic (timeEq_clock E.remote t)).trans (B.left _).symm

theorem pivot_beyond : E.b < L.f (1/16) := by
  exact lt_of_eq_of_lt L.chord.symm (L.increasing (by norm_num : (0:ℝ)<1/16))

/-- Any original traversal of an interior chart point away from the moving
fiber lies strictly outside the replaced parameter interval. -/
theorem stationary_at {ρ t : ℝ} (hw : ρ ≤ B.width) {p : Plane} (inside : p ∈ E.box B.width)
    (away : p.1 ≠ E.a) (hit : S.curve t = B.chart p) : ρ < |clock E.remote t| := by
  by_contra! bad
  have atA : (E.a,clock E.remote t) ∈ E.box B.width :=
    ⟨⟨by linarith [B.positive],by linarith [B.positive,E.before]⟩, abs_le.mp (bad.trans hw)⟩
  have coords := B.chart.injOn (B.inside atA) (B.inside inside) ((original_clock B t).symm.trans hit)
  exact away (congrArg Prod.fst coords).symm

/-- The three exceptional double points. The first parameter lies on the
moved strand and the second lies on a stationary branch. -/
def newPair (ρ s t : ℝ) : Prop :=
  (clock E.remote s=0 ∧ TimeEq t (L.f (1/16))) ∨
    ((clock E.remote s= -(ρ/2) ∨ clock E.remote s=ρ/2) ∧
      TimeEq t (E.other+B.k*clock E.remote s))

theorem newPair_hit {ρ s t : ℝ} (hr : 0<ρ) (hw : ρ ≤ B.width) (pair : newPair B L ρ s t) :
    pulled B L ρ s=pulled B L ρ t ∧ ρ < |clock E.remote t| := by
  let u := clock E.remote s
  have us : |u| ≤ B.width := by
    rcases pair with ⟨h,_⟩|⟨h|h,_⟩ <;> dsimp [u] <;> rw [h] <;> rw [abs_le] <;> constructor <;> linarith
  have inside := in_box B L (ρ:=ρ) us
  have eq := (moved_meets_original B L hr us t).mpr (by
    rcases pair with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h))
  have away : pushed L ρ u ≠ E.a := by
    rcases pair with ⟨h,_⟩|⟨h,_⟩
    · change pushed L ρ (clock E.remote s) ≠ E.a
      rw [h,pushed_center]
      exact (E.before.trans (pivot_beyond B L)).ne'
    · rw [(pushed_crossings L hr u).mpr h]
      exact E.before.ne'
  have off := stationary_at B hw inside away eq.symm
  exact ⟨eq.trans (pulled_fixed B L hr off.le).symm,off⟩

theorem mixed_pair {ρ s t : ℝ} (hr : 0<ρ) (hw : ρ ≤ B.width)
    (inside : |clock E.remote s| < ρ) (outside : ρ ≤ |clock E.remote t|)
    (eq : pulled B L ρ s=pulled B L ρ t) : newPair B L ρ s t := by
  rw [pulled_fixed B L hr outside] at eq
  rcases (moved_meets_original B L hr (inside.le.trans hw) t).mp eq with h|⟨_,h⟩|h
  · exact Or.inl h
  · have c := (timeEq_iff_clock E.remote t _).mp h
    have d := (timeEq_iff_clock E.remote s _).mp (timeEq_clock E.remote s)
    rw [←d] at c
    exact (inside.not_ge (c ▸ outside)).elim
  · exact Or.inr h

/-- Complete classification on the entire parameter circle: old double
points with both parameters stationary and exactly three exceptional pairs. -/
theorem pulled_double_points {ρ s t : ℝ} (hr : 0<ρ) (hw : ρ ≤ B.width) (ne : ¬TimeEq s t) :
    pulled B L ρ s=pulled B L ρ t ↔
    (ρ ≤ |clock E.remote s| ∧ ρ ≤ |clock E.remote t| ∧ S.curve s=S.curve t) ∨
      newPair B L ρ s t ∨ newPair B L ρ t s := by
  constructor
  · intro eq
    rcases lt_or_ge |clock E.remote s| ρ with hs|hs <;>
      rcases lt_or_ge |clock E.remote t| ρ with ht|ht
    · exact (ne ((timeEq_iff_clock E.remote s t).mpr
        (moved_injective B L (hs.le.trans hw) (ht.le.trans hw) eq))).elim
    · exact Or.inr (Or.inl (mixed_pair B L hr hw hs ht eq))
    · exact Or.inr (Or.inr (mixed_pair B L hr hw ht hs eq.symm))
    · exact Or.inl ⟨hs,ht,by simpa only [pulled_fixed B L hr hs,pulled_fixed B L hr ht] using eq⟩
  · rintro (⟨hs,ht,eq⟩|h|h)
    · rwa [pulled_fixed B L hr hs,pulled_fixed B L hr ht]
    · exact (newPair_hit B L hr hw h).1
    · exact (newPair_hit B L hr hw h).1.symm

end
end KnotRemanence.Oriented.EdgeStrip.Selected
