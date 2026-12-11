module

public import KnotRemanence.LocalToGlobalConnections
public import KnotRemanence.IndexedDoubleDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

def pathWallTimes {n : ℕ} (γ : ℝ → Fin 3 → ℝ) {u v : Fin n → ℝ} (p : Path u v) : Set unitInterval :=
  {t | p t ∈ coplanarityWalls γ n}

theorem pathWallTimes_trans_finite {n : ℕ} (γ : ℝ → Fin 3 → ℝ) {u v w : Fin n → ℝ}
    (p : Path u v) (q : Path v w) (hp : (pathWallTimes γ p).Finite)
    (hq : (pathWallTimes γ q).Finite) : (pathWallTimes γ (p.trans q)).Finite := by
  let l : unitInterval → unitInterval := fun t => ⟨t.val/2, by
    rcases t.property with ⟨h0,h1⟩
    constructor <;> linarith⟩
  let r : unitInterval → unitInterval := fun t => ⟨(t.val+1)/2, by
    rcases t.property with ⟨h0,h1⟩
    constructor <;> linarith⟩
  apply ((hp.image l).union (hq.image r)).subset
  intro t ht
  change (p.trans q) t ∈ coplanarityWalls γ n at ht
  rw [Path.trans_apply] at ht
  split_ifs at ht with h
  · apply Or.inl
    refine ⟨⟨2*t.val, by rcases t.property with ⟨h0,h1⟩; constructor <;> linarith⟩, ht, ?_⟩
    apply Subtype.ext
    dsimp [l]
    ring
  · apply Or.inr
    refine ⟨⟨2*t.val-1, by rcases t.property with ⟨h0,h1⟩; constructor <;> linarith⟩, ht, ?_⟩
    apply Subtype.ext
    dsimp [r]
    ring

theorem coordinateStepPath_finite_wall_times {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (j : Fin n) (a : (Fin m × Fin n) → ℝ)
    (hc : corner left right j.val a ∉ coplanarityWalls γ n) :
    (pathWallTimes γ (coordinateStepPath left right j a)).Finite := by
  have hf := stepExceptionalTimes_finite γ hγ left right j a hc
  apply (hf.preimage Subtype.val_injective.injOn).subset
  intro t ht
  exact ⟨t.property, ht⟩

theorem staircasePathTo_finite_wall_times {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (a : (Fin m × Fin n) → ℝ)
    (hc : ∀ k : Fin (n+1), corner left right k.val a ∉ coplanarityWalls γ n)
    (k : ℕ) (hk : k ≤ n) : (pathWallTimes γ (staircasePathTo left right a k hk)).Finite := by
  induction k with
  | zero =>
    have he : pathWallTimes γ (staircasePathTo left right a 0 hk) = ∅ := by
      ext t
      have hz : corner left right 0 a ∉ coplanarityWalls γ n := hc ⟨0,by omega⟩
      simp [pathWallTimes, staircasePathTo, hz]
    rw [he]
    exact finite_empty
  | succ k ih =>
    exact pathWallTimes_trans_finite γ _ _ (ih (by omega))
      (coordinateStepPath_finite_wall_times γ hγ left right ⟨k,by omega⟩ a (hc ⟨k,by omega⟩))

theorem staircasePath_finite_wall_times {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (a : (Fin m × Fin n) → ℝ)
    (hc : ∀ k : Fin (n+1), corner left right k.val a ∉ coplanarityWalls γ n) :
    (pathWallTimes γ (staircasePath left right a)).Finite :=
  staircasePathTo_finite_wall_times γ hγ left right a hc n le_rfl

theorem coordinateStepPath_range_subset_to {m n : ℕ} (left right : Fin m)
    (a : (Fin m × Fin n) → ℝ) (j : Fin n) (k : ℕ) (hk : k ≤ n) (hj : j.val < k) :
    range (coordinateStepPath left right j a) ⊆ range (staircasePathTo left right a k hk) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change range (coordinateStepPath left right j a) ⊆
      range ((staircasePathTo left right a k (by omega)).trans
        (coordinateStepPath left right ⟨k,by omega⟩ a))
    rw [Path.trans_range]
    by_cases he : j.val = k
    · have hjj : j = (⟨k,by omega⟩ : Fin n) := Fin.ext he
      rw [hjj]
      exact subset_union_right
    · exact (ih (by omega) (by omega)).trans subset_union_left

theorem coordinateStep_mem_staircase {m n : ℕ} (left right : Fin m)
    (a : (Fin m × Fin n) → ℝ) (j : Fin n) (t : ℝ) (ht : t ∈ Icc 0 1) :
    coordinateStep left right j a t ∈ range (staircasePath left right a) :=
  coordinateStepPath_range_subset_to left right a j n le_rfl j.isLt
    (mem_range_self (⟨t,ht⟩ : unitInterval))

/-- A finite, explicit composition of wall-free paths and coordinate staircases.
Staircase corners are wall-free and every staircase avoids the actual bad set.
The following theorems verify finite event times and ordinary step crossings. -/
inductive SourceMotion {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (D : Set (Fin n → ℝ)) :
    (Fin n → ℝ) → (Fin n → ℝ) → Type where
  | wallFree {u v} (p : Path u v) (hD : ∀ t, p t ∈ D)
      (hW : ∀ t, p t ∉ coplanarityWalls γ n) : SourceMotion γ D u v
  | staircase {m : ℕ} (left right : Fin m) (a : (Fin m × Fin n) → ℝ)
      (hD : ∀ t, staircasePath left right a t ∈ D)
      (hB : ∀ t, staircasePath left right a t ∉ badConfigurations γ n)
      (hC : ∀ k : Fin (n+1), corner left right k.val a ∉ coplanarityWalls γ n) :
      SourceMotion γ D (fun i => a (left,i)) (fun i => a (right,i))
  | trans {u v w} : SourceMotion γ D u v → SourceMotion γ D v w → SourceMotion γ D u w

def SourceMotion.path {n : ℕ} {γ : ℝ → Fin 3 → ℝ} {D : Set (Fin n → ℝ)}
    {u v : Fin n → ℝ} : SourceMotion γ D u v → Path u v
  | .wallFree p _ _ => p
  | .staircase l r a _ _ _ => staircasePath l r a
  | .trans p q => p.path.trans q.path

theorem SourceMotion.in_domain {n : ℕ} {γ : ℝ → Fin 3 → ℝ} {D : Set (Fin n → ℝ)}
    {u v : Fin n → ℝ} (p : SourceMotion γ D u v) : ∀ t, p.path t ∈ D := by
  induction p with
  | wallFree p hD _ => exact hD
  | staircase l r a hD _ _ => exact hD
  | trans p q ihp ihq => exact path_trans_property p.path q.path (fun x => x ∈ D) ihp ihq

theorem SourceMotion.avoids_bad {n : ℕ} (hn : 4 ≤ n) {γ : ℝ → Fin 3 → ℝ}
    {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ} (p : SourceMotion γ D u v) :
    ∀ t, p.path t ∉ badConfigurations γ n := by
  induction p with
  | wallFree p _ hW => exact fun t h => hW t (badConfigurations_subset_walls γ hn h)
  | staircase l r a _ hB _ => exact hB
  | trans p q ihp ihq => exact path_trans_property p.path q.path (fun x => x ∉ badConfigurations γ n) ihp ihq

theorem SourceMotion.finite_wall_times {n : ℕ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ} (p : SourceMotion γ D u v) :
    (pathWallTimes γ p.path).Finite := by
  induction p with
  | wallFree p hD hW =>
    have he : pathWallTimes γ p = ∅ := by ext t; simp [pathWallTimes, hW t]
    change (pathWallTimes γ p).Finite
    rw [he]
    exact finite_empty
  | staircase l r a hD hB hC => exact staircasePath_finite_wall_times γ hγ l r a hC
  | trans p q ihp ihq => exact pathWallTimes_trans_finite γ p.path q.path ihp ihq

/-- Each event-bearing piece of a certified motion has the actual nonzero time
derivative certificate, not an assumed transverse-crossing property. -/
theorem certified_staircase_ordinary_events {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (a : (Fin m × Fin n) → ℝ)
    (hB : ∀ t, staircasePath left right a t ∉ badConfigurations γ n)
    (hC : ∀ k : Fin (n+1), corner left right k.val a ∉ coplanarityWalls γ n) :
    ∀ (j : Fin n) t, t ∈ stepExceptionalTimes γ left right j a →
      ∃ q : Fin 4 → Fin n, Function.Injective q ∧ stepVolume γ left right j a q t = 0 ∧
        (∀ r : Fin 4 → Fin n, Function.Injective r →
          stepVolume γ left right j a r t = 0 → range r = range q) ∧
        ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (stepVolume γ left right j a q) b t := by
  apply (staircase_finite_ordinary_events γ hγ left right a
    (fun j => hC ⟨j.val,by omega⟩) ?_).2
  intro j t ht
  obtain ⟨s,hs⟩ := coordinateStep_mem_staircase left right a j t ht
  rw [← hs]
  exact hB s


/-- Apply the fixed source to every vertex of the certified parameter path. -/
def SourceMotion.sourcePath {n : ℕ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ} (p : SourceMotion γ D u v) :
    Path (fun i => γ (u i)) (fun i => γ (v i)) :=
  p.path.map (continuous_pi (fun i => continuous_pi (fun j =>
    (continuous_iff_continuousAt.mpr (fun t => (hγ j t).continuousAt)).comp (continuous_apply i))))

theorem SourceMotion.sourcePath_vertex {n : ℕ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ} (p : SourceMotion γ D u v)
    (t : unitInterval) (i : Fin n) : p.sourcePath hγ t i = γ (p.path t i) := rfl

theorem SourceMotion.endpoints_off_walls {n : ℕ} {γ : ℝ → Fin 3 → ℝ}
    {D : Set (Fin n → ℝ)} {u v : Fin n → ℝ} (p : SourceMotion γ D u v) :
    u ∉ coplanarityWalls γ n ∧ v ∉ coplanarityWalls γ n := by
  induction p with
  | wallFree p hD hW => exact ⟨by simpa using hW 0, by simpa using hW 1⟩
  | staircase l r a hD hB hC =>
    exact ⟨by simpa only [corner_zero] using hC ⟨0,by omega⟩,
      by simpa only [corner_end] using hC ⟨n,by omega⟩⟩
  | trans p q ihp ihq => exact ⟨ihp.1,ihq.2⟩

end
end KnotRemanence
