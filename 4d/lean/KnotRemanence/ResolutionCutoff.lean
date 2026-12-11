module

public import KnotRemanence.FiniteType

@[expose] public section
namespace KnotRemanence

/-- Prefix the extra resolution choices, leaving the specified (d+1)-cube
as the suffix. The recursive ordering matches `altSum`. -/
def joinResolutionCubes : (m n : ℕ) → Cube m → Cube n → Cube (n+m)
  | 0, _, _, y => y
  | m+1, n, x, y => cubeCons (x 0) (joinResolutionCubes m n (fun i => x i.succ) y)

theorem joinResolutionCubes_cons (m n : ℕ) (b : Bool) (x : Cube m) (y : Cube n) :
    joinResolutionCubes (m+1) n (cubeCons b x) y =
      cubeCons b (joinResolutionCubes m n x y) := rfl

theorem altSum_joinResolutionCubes {G : Type*} [AddCommGroup G]
    (m n : ℕ) (f : Cube (n+m) → G) :
    altSum (n+m) f = altSum m (fun x => altSum n (fun y => f (joinResolutionCubes m n x y))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (altSum (n+m) (fun z => f (cubeCons false z)) -
      altSum (n+m) (fun z => f (cubeCons true z))) = _
    rw [ih,ih]
    rfl

/-- A resolution system at d+1 chords kills every larger cube whose
(d+1)-dimensional suffix faces are genuine cubes of that system. -/
theorem higher_resolution_cube_vanishes {K S G : Type*} [AddCommGroup G]
    {d : ℕ} (R : ResolutionSystem K S d) (v : K → G) (hv : HasOrder R v) (m : ℕ)
    (f : Cube ((d+1)+m) → K)
    (hfaces : ∀ x, ∃ s : S, ∀ y, f (joinResolutionCubes m (d+1) x y) = R.resolve s y) :
    altSum ((d+1)+m) (fun z => v (f z)) = 0 := by
  rw [altSum_joinResolutionCubes]
  have hzero : (fun x => altSum (d+1) (fun y => v (f (joinResolutionCubes m (d+1) x y)))) =
      (fun _ => (0 : G)) := by
    funext x
    obtain ⟨s,hs⟩ := hfaces x
    simp_rw [hs]
    exact hv s
  rw [hzero,altSum_zero]

end KnotRemanence
