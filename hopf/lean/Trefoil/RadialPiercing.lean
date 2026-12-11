import TrexagonCompat
import Trefoil.ContactPiercing
namespace Trefoil.Cone
open Set

def rayDifference (V E F : Point) (r : ℝ) := mix V E r - F

set_option maxHeartbeats 1600000 in
private theorem coordinates (Z U V E F : Point) (den : orient Z U F E-orient Z U F V ≠ 0)
    (r : ℝ) :
    rayDifference V E F r =
      (piercingChart Z U V E F).re • (Z-F) +
      (piercingChart Z U V E F).im • (U-F) +
      (r+orient Z U F V/(orient Z U F E-orient Z U F V)) • (E-V) := by
  apply Prod.ext
  · simp [rayDifference,mix,piercingChart]; field_simp [den]; simp [orient]; ring
  · apply Prod.ext <;> simp [rayDifference,mix,piercingChart] <;> field_simp [den] <;> simp [orient] <;> ring

private theorem unique_coeff (Z U V E F : Point) (hn : orient Z U F E-orient Z U F V ≠ 0)
    {x y t : ℝ} (zero : x • (Z-F)+y • (U-F)+t • (E-V)=0) : x=0 ∧ y=0 ∧ t=0 := by
  have ex := congrArg Prod.fst zero
  have ey := congrArg (fun p : Point => p.2.1) zero
  have ez := congrArg (fun p : Point => p.2.2) zero
  change x*(Z.1-F.1)+y*(U.1-F.1)+t*(E.1-V.1)=0 at ex
  change x*(Z.2.1-F.2.1)+y*(U.2.1-F.2.1)+t*(E.2.1-V.2.1)=0 at ey
  change x*(Z.2.2-F.2.2)+y*(U.2.2-F.2.2)+t*(E.2.2-V.2.2)=0 at ez
  let A := Z-F
  let B := U-F
  let C := E-V
  let det (a b c : Point) := orient 0 a b c
  have D : det A B C = orient Z U F E-orient Z U F V := by simp [det,A,B,C,orient]; ring
  have n : det A B C ≠ 0 := D ▸ hn
  have z := congrArg (det · B C) zero
  have w := congrArg (fun p => det A p C) zero
  have h := congrArg (det A B) zero
  change det (x • A+y • B+t • C) B C = det 0 B C at z
  change det A (x • A+y • B+t • C) C = det A 0 C at w
  change det A B (x • A+y • B+t • C) = det A B 0 at h
  have X : x*det A B C=0 := by simpa [det,orient] using! (show x*det A B C=0 by
      dsimp [det,orient] at z ⊢; linear_combination z)
  have Y : y*det A B C=0 := by dsimp [det,orient] at w ⊢; linear_combination w
  have T : t*det A B C=0 := by dsimp [det,orient] at h ⊢; linear_combination h
  exact ⟨(mul_eq_zero.mp X).resolve_right n,(mul_eq_zero.mp Y).resolve_right n,(mul_eq_zero.mp T).resolve_right n⟩

abbrev RayBox := (Time × Time) × Time
def rayBoundary : Set RayBox := {p | p.1 ∈ Tangle.boxBoundary ∨ p.2=0 ∨ p.2=1}

theorem lift_ray_repair (Z U V : Point) (E F : C(Time,Point))
    (above : ∀ s, 0<orient Z U (F s) V) (below : ∀ t s, orient Z U (F s) (E t)<0)
    (g : C(Time × Time,ℂ)) (nz : ∀ p, g p≠0)
    (rim : EqOn g (fun p => piercingChart Z U V (E p.1) (F p.2)) Tangle.boxBoundary) :
    ∃ G : C(RayBox,Point), (∀ p, G p≠0) ∧
      EqOn G (fun p => rayDifference V (E p.1.1) (F p.1.2) p.2) rayBoundary := by
  let d (p : Time × Time) := orient Z U (F p.2) (E p.1)-orient Z U (F p.2) V
  have dn (p) : d p≠0 := (sub_neg.mpr ((below _ _).trans (above _))).ne
  let k (p : Time × Time) := -orient Z U (F p.2) V / d p
  have pos (p) : 0<k p := div_pos_of_neg_of_neg (neg_neg_of_pos (above _)) (sub_neg.mpr ((below _ _).trans (above _)))
  have lt (p) : k p<1 := by
    apply (div_lt_one_of_neg (sub_neg.mpr ((below p.1 p.2).trans (above p.2)))).mpr
    linarith [below p.1 p.2]
  let B (p : Time × Time) := piercingChart Z U V (E p.1) (F p.2)
  have co (a b c d : Time × Time → Point) (ha : Continuous a) (hb : Continuous b)
      (hc : Continuous c) (hd : Continuous d) : Continuous (fun x => orient (a x) (b x) (c x) (d x)) := by
    unfold orient
    fun_prop
  have ce : Continuous (fun v : Time × Time => E v.1) := E.continuous.comp continuous_fst
  have cf : Continuous (fun v : Time × Time => F v.2) := F.continuous.comp continuous_snd
  have cv := co (fun _ => Z) (fun _ => U) (fun v => F v.2) (fun _ => V)
    continuous_const continuous_const cf continuous_const
  have cden := (co (fun _ => Z) (fun _ => U) (fun v => F v.2) (fun v => E v.1)
    continuous_const continuous_const cf ce).sub cv
  have cB : Continuous B := by
    have cp := ((co (fun _ => V) (fun v => E v.1) (fun _ => U) (fun v => F v.2)
      continuous_const ce continuous_const cf).div cden dn).prodMk
      ((co (fun _ => V) (fun v => E v.1) (fun v => F v.2) (fun _ => Z)
      continuous_const ce cf continuous_const).div cden dn)
    exact Complex.equivRealProdCLM.symm.continuous.comp cp
  have ck : Continuous k := cv.neg.div cden dn
  let weight (p : RayBox) := (p.2:ℝ)*(1-(p.2:ℝ))/(k p.1*(1-k p.1))
  have cw : Continuous weight := by unfold weight; fun_prop (disch := exact fun p => mul_ne_zero (pos _).ne' (sub_pos.mpr (lt _)).ne')
  let h (p : RayBox) := B p.1 + weight p • (g p.1-B p.1)
  let G (p : RayBox) := (h p).re • (Z-F p.1.2)+(h p).im • (U-F p.1.2)+((p.2:ℝ)-k p.1) • (E p.1.1-V)
  have ch : Continuous h := (cB.comp continuous_fst).add (cw.smul ((g.continuous.sub cB).comp continuous_fst))
  have cG : Continuous G := by dsimp only [G]; fun_prop
  refine ⟨⟨G,cG⟩,?_,?_⟩
  · intro p bad
    obtain ⟨re,im,r⟩ := unique_coeff Z U V (E p.1.1) (F p.1.2) (dn p.1) bad
    have eq : (p.2:ℝ)=k p.1 := sub_eq_zero.mp r
    have wt : weight p=1 := by dsimp [weight]; rw [eq,div_self (mul_ne_zero (pos _).ne' (sub_pos.mpr (lt _)).ne')]
    have val : h p=g p.1 := by simp [h,wt]
    apply nz p.1
    exact Complex.ext (val ▸ re) (val ▸ im)
  · intro p hp
    have trace : h p=B p.1 := by
      rcases hp with h₁|h₀|h₁
      · have e : g p.1=B p.1 := rim h₁
        simp [h,e]
      · simp [h,weight,h₀]
      · simp [h,weight,h₁]
    change G p=rayDifference V (E p.1.1) (F p.1.2) (p.2:ℝ)
    rw [coordinates Z U V _ _ (dn p.1)]
    simp only [G,trace,k,neg_div,sub_neg_eq_add,d,B]

theorem pierces_of_radial_obstruction (Z U V : Point) (E F : C(Time,Point))
    (above : ∀ s, 0<orient Z U (F s) V) (below : ∀ t s, orient Z U (F s) (E t)<0)
    (rim : ∀ p ∈ rayBoundary, rayDifference V (E p.1.1) (F p.1.2) p.2 ≠ 0)
    (essential : ¬ ∃ G : C(RayBox,Point), (∀ p, G p≠0) ∧
      EqOn G (fun p => rayDifference V (E p.1.1) (F p.1.2) p.2) rayBoundary) :
    ∃ p ∉ Tangle.boxBoundary, Pierces Z U (F p.2) V (E p.1) := by
  apply (private_arc_piercing_or_repair Z U V E F above below ?_).resolve_left
  · rintro ⟨g,nz,tr⟩; exact essential (lift_ray_repair Z U V E F above below g nz tr)
  · intro p hp eq
    let D := orient Z U (F p.2) (E p.1)-orient Z U (F p.2) V
    have neg : D<0 := sub_neg.mpr ((below _ _).trans (above _))
    let r := -orient Z U (F p.2) V/D
    have pos : 0<r := div_pos_of_neg_of_neg (neg_neg_of_pos (above _)) neg
    have lt : r<1 := by apply (div_lt_one_of_neg neg).mpr; dsimp [D]; linarith [below p.1 p.2]
    let t : Time := ⟨r,pos.le,lt.le⟩
    apply rim (p,t) (Or.inl hp)
    rw [coordinates Z U V _ _ neg.ne,eq]
    simp [t,r,D,neg_div]

end Trefoil.Cone
