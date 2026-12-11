import PulledCrossings
namespace KnotRemanence.Oriented.EdgeStrip.Selected
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

def clock (r t : ℝ) := Int.fract (t-r+1/2)-1/2

theorem clock_period (r : ℝ) : Function.Periodic (clock r) 1 := by
  intro t
  simp only [clock,show t+1-r+1/2=(t-r+1/2)+1 by ring,Int.fract_add_one]

theorem clock_near {r u : ℝ} (lo : -(1/2) ≤ u) (hi : u < 1/2) : clock r (r+u) = u := by
  rw [clock,show r+u-r+1/2=u+1/2 by ring,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
  ring

def pulled (ρ t : ℝ) := moved B L ρ (clock E.remote t)

theorem pulled_periodic (ρ : ℝ) : Function.Periodic (pulled B L ρ) 1 :=
  fun t => congrArg (moved B L ρ) (clock_period _ t)

theorem pulled_fixed {ρ t : ℝ} (hr : 0<ρ) (off : ρ ≤ |clock E.remote t|) :
    pulled B L ρ t=S.curve t := by
  unfold pulled moved
  rw [pushed_off L hr off,B.left]
  let x := t-E.remote+1/2
  have h : E.remote+clock E.remote t=t-(⌊x⌋:ℝ) := by unfold clock Int.fract x; ring
  rw [h]
  simpa using S.periodic.sub_int_mul_eq (x:=t) ⌊x⌋

theorem pulled_local {ρ u : ℝ} (lo : -(1/2) ≤ u) (hi : u < 1/2) :
    pulled B L ρ (E.remote+u) = moved B L ρ u :=
  by unfold pulled; rw [clock_near lo hi]

end
end KnotRemanence.Oriented.EdgeStrip.Selected
