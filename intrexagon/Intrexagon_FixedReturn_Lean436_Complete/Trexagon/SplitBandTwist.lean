import TrexagonCompat
import Trefoil.FiberFrame
import Trefoil.Ambient

namespace Trefoil.SplitBand
open Planar Set
noncomputable section

def radialLevel (x : Space) := (x 0)^2 + ‖side x‖^2

def angle (a b r : ℝ) : ℝ := (2*Real.pi) * max 0 (min 1 ((b-r)/(b-a)))

def twist (a b t : ℝ) (x : Space) : Space :=
  pack (x 0) (Complex.exp (((t*angle a b (radialLevel x) : ℝ) : ℂ)*Complex.I)*side x)

theorem twist_radialLevel (a b t : ℝ) (x : Space) :
    radialLevel (twist a b t x)=radialLevel x := by
  simp only [radialLevel,twist,pack_zero,side_pack,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem twist_reverse (a b t : ℝ) (x : Space) : twist a b (-t) (twist a b t x)=x := by
  have same := twist_radialLevel a b t x
  unfold twist at same ⊢
  rw [same]
  simp only [pack_zero,side_pack]
  rw [←mul_assoc,←Complex.exp_add]
  have ex (w : ℝ) : (((-t)*w:ℝ):ℂ)*Complex.I+((t*w:ℝ):ℂ)*Complex.I=0 := by push_cast; ring
  simp [ex]

theorem twist_far (a b t : ℝ) (ab : a<b) {x : Space} (hx : b≤radialLevel x) :
    twist a b t x=x := by
  have h : (b-radialLevel x)/(b-a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr ab.le)
  have k : min 1 ((b-radialLevel x)/(b-a)) ≤ 0 := (min_le_right _ _).trans h
  simp [twist,angle,max_eq_left k]

theorem twist_full_near (a b : ℝ) (ab : a<b) {x : Space} (hx : radialLevel x≤a) :
    twist a b 1 x=x := by
  have h : 1 ≤ (b-radialLevel x)/(b-a) :=
    (one_le_div (sub_pos.mpr ab)).mpr (by linarith)
  simp [twist,angle,min_eq_left h,Complex.exp_two_pi_mul_I]

theorem twist_motion (a b : ℝ) (ab : a<b) (S : Set Space) :
    AmbientIsotopicFixing {x | b≤radialLevel x} S (twist a b 1 '' S) := by
  have cont (k : Time → ℝ) (ck : Continuous k) :
      Continuous (fun p : Time × Space => twist a b (k p.1) p.2) := by
    have cr : Continuous radialLevel := by
      unfold radialLevel
      exact ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.pow 2).add (side.continuous.norm.pow 2)
    have ca : Continuous (angle a b) := by unfold angle; fun_prop
    have f := (ck.comp continuous_fst).mul (ca.comp (cr.comp continuous_snd))
    exact continuous_pack ((EuclideanSpace.proj 0).continuous.comp continuous_snd)
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp f).mul continuous_const)).mul
        (side.continuous.comp continuous_snd))
  have cf := cont (fun t => t.val) continuous_subtype_val
  have ci := cont (fun t => -t.val) continuous_subtype_val.neg
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := twist a b t.val
    invFun := twist a b (-t.val)
    left_inv := twist_reverse a b t.val
    right_inv := fun x => by simpa using! twist_reverse a b (-t.val) x
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,ci,?_,?_,rfl⟩
  · intro x; change twist a b 0 x=x; simp [twist]
  · intro t x hx; exact twist_far a b t ab hx

theorem unknot_iff_twisted_shell {a b : ℝ} (ab : a<b) (S : Set Space) :
    let inside := {x : Space | radialLevel x∈Ioo a b}
    IsUnknot S ↔ IsUnknot ((S \ inside) ∪ twist a b 1 '' (S ∩ inside)) := by
  let shell : Set Space := {x : Space | radialLevel x∈Ioo a b}
  have fixed {x : Space} (outside : x ∉ shell) : twist a b 1 x=x := by
    change ¬ (a<radialLevel x ∧ radialLevel x<b) at outside
    rcases le_or_gt (radialLevel x) a with small|mid
    · exact twist_full_near a b ab small
    · exact twist_far a b 1 ab (le_of_not_gt (fun h => outside ⟨mid,h⟩))
  have im : twist a b 1 '' S=(S \ shell) ∪ twist a b 1 '' (S ∩ shell) := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      by_cases hs : y∈shell
      · exact Or.inr ⟨y,⟨hy,hs⟩,rfl⟩
      · rw [fixed hs]; exact Or.inl ⟨hy,hs⟩
    · rintro (⟨hx,hn⟩|⟨y,⟨hy,_⟩,rfl⟩)
      · exact ⟨x,hx,fixed hn⟩
      · exact ⟨y,hy,rfl⟩
  have iso := (twist_motion a b ab S).forget
  rw [im] at iso
  exact ⟨fun u => iso.symm.trans u,fun u => iso.trans u⟩

def rail (a b c t : ℝ) (hand : Bool) : Space :=
  pack (Real.sqrt (a+(b-a)*t-c^2))
    ((c:ℂ)*Complex.exp (((if hand then -(Real.pi*t) else Real.pi*t : ℝ):ℂ)*Complex.I))

theorem rail_level (a b c t : ℝ) (h : c^2≤ a+(b-a)*t) (hand : Bool) :
    radialLevel (rail a b c t hand) = a+(b-a)*t := by
  simp only [radialLevel,rail,pack_zero,side_pack,norm_mul,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real,Real.norm_eq_abs,mul_one,sq_abs,Real.sq_sqrt (sub_nonneg.mpr h)]
  ring

theorem twist_swaps_rails (a b c t : ℝ) (ab : a<b) (ct : c^2≤a) (ht : t∈Icc (0:ℝ) 1) :
    twist a b 1 (rail a b c t false)=rail a b c t true := by
  have diff := sub_pos.mpr ab
  have level : c^2 ≤ a+(b-a)*t :=
    ct.trans (le_add_of_nonneg_right (mul_nonneg diff.le ht.1))
  have frac : (b-(a+(b-a)*t))/(b-a)=1-t := by field_simp [diff.ne'] <;> ring
  have bound : min 1 (1-t) = 1-t := min_eq_right (by linarith [ht.1])
  have bound' : max 0 (1-t)=1-t := max_eq_right (by linarith [ht.2])
  unfold twist
  rw [rail_level a b c t level]
  simp only [angle,frac,bound,bound',one_mul,rail,Bool.false_eq_true,↓reduceIte,
    pack_zero,side_pack]
  rw [mul_left_comm,←Complex.exp_add]
  have iden : (((2*Real.pi*(1-t):ℝ):ℂ)*Complex.I+((Real.pi*t:ℝ):ℂ)*Complex.I)=
      2*(Real.pi:ℂ)*Complex.I+((-(Real.pi*t):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [iden,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]

def halfTwistRails (a b c : ℝ) (hand : Bool) : Set Space :=
  {x | ∃ s∈Icc (0:ℝ) 1, x=rail a b c s hand ∨ x=rail a b (-c) s hand}

theorem crossing_switch_on_split_band_collar {a b c : ℝ} (ab : a<b) (ct : c^2≤a)
    (outside : Set Space) (clear : ∀ x∈outside, radialLevel x≤a ∨ b≤radialLevel x) :
    AmbientIsotopic (outside ∪ halfTwistRails a b c false)
      (outside ∪ halfTwistRails a b c true) := by
  have change := (twist_motion a b ab (outside ∪ halfTwistRails a b c false)).forget
  have extfixed (x : Space) (hx : x∈outside) : twist a b 1 x=x := by
    rcases clear x hx with e|e
    · exact twist_full_near a b ab e
    · exact twist_far a b 1 ab e
  have ct' : (-c)^2≤a := by simpa using! ct
  have eq : twist a b 1 '' (outside ∪ halfTwistRails a b c false)=outside ∪ halfTwistRails a b c true := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      rcases hy with hy|⟨s,hs,rfl|rfl⟩
      · rw [extfixed y hy]; exact Or.inl hy
      · exact Or.inr ⟨s,hs,Or.inl (twist_swaps_rails a b c s ab ct hs)⟩
      · exact Or.inr ⟨s,hs,Or.inr (twist_swaps_rails a b (-c) s ab ct' hs)⟩
    · rintro (hx|⟨s,hs,rfl|rfl⟩)
      · exact ⟨x,Or.inl hx,extfixed x hx⟩
      · exact ⟨_,Or.inr ⟨s,hs,Or.inl rfl⟩,twist_swaps_rails a b c s ab ct hs⟩
      · exact ⟨_,Or.inr ⟨s,hs,Or.inr rfl⟩,twist_swaps_rails a b (-c) s ab ct' hs⟩
  rwa [eq] at change

end
end Trefoil.SplitBand
