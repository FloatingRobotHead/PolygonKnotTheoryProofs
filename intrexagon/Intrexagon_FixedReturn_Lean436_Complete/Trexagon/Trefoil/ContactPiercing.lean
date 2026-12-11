import TrexagonCompat
import Trefoil.ContactWinding
import Trefoil.Piercing

namespace Trefoil.Cone
open Set

noncomputable def piercingChart (Z U V E F : Point) : ℂ :=
  let den := orient Z U F E - orient Z U F V
  ⟨orient V E U F / den, orient V E F Z / den⟩

private theorem pierces_of_chart (Z U V E F : Point) (pos : 0 < orient Z U F V)
    (neg : orient Z U F E < 0) (x : 0 < (piercingChart Z U V E F).re)
    (y : 0 < (piercingChart Z U V E F).im)
    (interior : (piercingChart Z U V E F).re + (piercingChart Z U V E F).im < 1) :
    Pierces Z U F V E := by
  let k := orient Z U F E - orient Z U F V
  have hk : k < 0 := sub_neg.mpr (neg.trans pos)
  change 0 < orient V E U F / k at x
  change 0 < orient V E F Z / k at y
  change orient V E U F / k + orient V E F Z / k < 1 at interior
  have sum : orient V E U F + orient V E F Z + orient V E Z U = k := by
    dsimp [k,orient]; ring
  rw [←add_div,div_lt_one_of_neg hk] at interior
  apply negative_piercing pos neg ((div_pos_iff.mp x).resolve_left (fun h => (not_lt_of_ge hk.le) h.2)).1
    ((div_pos_iff.mp y).resolve_left (fun h => (not_lt_of_ge hk.le) h.2)).1
  linarith

theorem private_arc_piercing_or_repair (Z U V : Point) (E F : C(Time,Point))
    (above : ∀ s, 0 < orient Z U (F s) V)
    (below : ∀ t s, orient Z U (F s) (E t) < 0)
    (rim : ∀ v ∈ Tangle.boxBoundary, piercingChart Z U V (E v.1) (F v.2) ≠ 0) :
    (∃ g : C(Time × Time,ℂ), (∀ v, g v ≠ 0) ∧
      EqOn g (fun v => piercingChart Z U V (E v.1) (F v.2)) Tangle.boxBoundary) ∨
    ∃ v ∉ Tangle.boxBoundary, Pierces Z U (F v.2) V (E v.1) := by
  classical
  let f : C(Time × Time,ℂ) := ⟨fun v => piercingChart Z U V (E v.1) (F v.2),by
    have den (v : Time × Time) : orient Z U (F v.2) (E v.1) - orient Z U (F v.2) V ≠ 0 :=
      (sub_neg.mpr ((below _ _).trans (above _))).ne
    let coord (v : Time × Time) := ((piercingChart Z U V (E v.1) (F v.2)).re,
      (piercingChart Z U V (E v.1) (F v.2)).im)
    change Continuous (Complex.equivRealProdCLM.symm ∘ coord)
    apply Complex.equivRealProdCLM.symm.continuous.comp
    have co (a b c d : Time × Time → Point) (ha : Continuous a) (hb : Continuous b)
        (hc : Continuous c) (hd : Continuous d) : Continuous (fun x => orient (a x) (b x) (c x) (d x)) := by
      unfold orient
      fun_prop
    have ce : Continuous (fun v : Time × Time => E v.1) := E.continuous.comp continuous_fst
    have cf : Continuous (fun v : Time × Time => F v.2) := F.continuous.comp continuous_snd
    have cd := (co (fun _ => Z) (fun _ => U) (fun v => F v.2) (fun v => E v.1)
      continuous_const continuous_const cf ce).sub
      (co (fun _ => Z) (fun _ => U) (fun v => F v.2) (fun _ => V)
      continuous_const continuous_const cf continuous_const)
    exact ((co (fun _ => V) (fun v => E v.1) (fun _ => U) (fun v => F v.2)
      continuous_const ce continuous_const cf).div cd den).prodMk
      ((co (fun _ => V) (fun v => E v.1) (fun v => F v.2) (fun _ => Z)
      continuous_const ce cf continuous_const).div cd den)⟩
  by_cases repair : ∃ g : C(Time × Time,ℂ), (∀ v, g v ≠ 0) ∧ EqOn g f Tangle.boxBoundary
  · exact Or.inl repair
  right
  obtain ⟨δ,dpos,cover⟩ := Tangle.covers_small_targets f rim repair
  let h := min δ 1 / 4
  have hp : 0 < h := by dsimp [h]; positivity
  have hd : 2*h < δ := by dsimp [h]; linarith [min_le_left δ 1]
  have h2 : h+h < 1 := by dsimp [h]; linarith [min_le_right δ 1]
  let y : ℂ := (h:ℂ) + (h:ℂ)*Complex.I
  have small : ‖y‖ < δ := by
    apply lt_of_le_of_lt (norm_add_le ..)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    linarith
  obtain ⟨v,interior,hit⟩ := cover y small
  have re : (piercingChart Z U V (E v.1) (F v.2)).re = h := by
    simpa [f,y] using! congrArg Complex.re hit
  have im : (piercingChart Z U V (E v.1) (F v.2)).im = h := by
    simpa [f,y] using! congrArg Complex.im hit
  exact ⟨v,interior,pierces_of_chart _ _ _ _ _ (above _) (below _ _)
    (re ▸ hp) (im ▸ hp) (by rw [re,im]; exact h2)⟩

end Trefoil.Cone
