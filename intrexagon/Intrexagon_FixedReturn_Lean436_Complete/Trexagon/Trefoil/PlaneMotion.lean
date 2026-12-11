import TrexagonCompat
import Trefoil.Diagram
import Trefoil.DiagramLift

namespace Trefoil.Diagram
open Set

theorem lift_plane_motion (F : Time → Plane ≃ₜ Plane)
    (cf : Continuous fun z : Time × Plane => F z.1 z.2)
    (ci : Continuous fun z : Time × Plane => (F z.1).symm z.2)
    (start : ∀ p, F 0 p = p) (S : Set Space) :
    AmbientIsotopic S ((fun x => liftPoint (F 1 (planar x)) (x 2)) '' S) := by
  have pC : Continuous planar := by unfold planar; fun_prop
  have c (G : Time → Plane ≃ₜ Plane) (cg : Continuous fun z : Time × Plane => G z.1 z.2) :
      Continuous (fun z : Time × Space => liftPoint (G z.1 (planar z.2)) (z.2 2)) := by
    have cgp := cg.comp (continuous_fst.prodMk (pC.comp continuous_snd))
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro k
    fin_cases k
    · exact cgp.fst
    · exact cgp.snd
    · change Continuous (fun z : Time × Space => z.2 2)
      fun_prop
  have f := c F cf
  have g := c (fun t => (F t).symm) ci
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := fun x => liftPoint (F t (planar x)) (x 2)
    invFun := fun x => liftPoint ((F t).symm (planar x)) (x 2)
    left_inv := fun x => by ext i; fin_cases i <;> simp [planar,liftPoint]
    right_inv := fun x => by ext i; fin_cases i <;> simp [planar,liftPoint]
    continuous_toFun := f.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := g.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,f,g,?_,rfl⟩
  intro x
  change liftPoint (F 0 (planar x)) (x 2) = x
  rw [start]
  ext i; fin_cases i <;> rfl

theorem oblique_motion (S : Set Space) :
    AmbientIsotopic S ((fun x => liftPoint (screen x) (x 2)) '' S) := by
  let f (t : Time) (x : Space) : Space := !₂[x 0-t.val*x 2,x 1,x 2]
  let g (t : Time) (x : Space) : Space := !₂[x 0+t.val*x 2,x 1,x 2]
  have cf : Continuous fun z : Time × Space => f z.1 z.2 := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k; fin_cases k <;> simp [f,Function.comp_def] <;> fun_prop
  have cg : Continuous fun z : Time × Space => g z.1 z.2 := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k; fin_cases k <;> simp [g,Function.comp_def] <;> fun_prop
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := f t, invFun := g t
    left_inv := fun x => by ext i; fin_cases i <;> simp [f,g]
    right_inv := fun x => by ext i; fin_cases i <;> simp [f,g]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,cg,?_,?_⟩
  · intro x; change f _ x = x; ext i; fin_cases i <;> simp [f]
  · apply congrArg (fun f : Space → Space => f '' S)
    funext x; change f _ x = _; simp [f,screen,liftPoint]

end Trefoil.Diagram
