import TrexagonCompat
import AxisPreservingMotion

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal
noncomputable section

noncomputable def linearCapHeight (a h t : ℝ) : ℝ := (1-t)*a+t*h

noncomputable def diagonalCapPoint (X U V : Space) (a b u : ℝ) : Space :=
  X+((1-u)*a) • U+(u*b) • V

noncomputable def diagonalCapSweep (X U V : Space) (a b h : ℝ) : Set Space :=
  (fun z : ℝ × ℝ => diagonalCapPoint X U V
    (linearCapHeight a h z.1) (linearCapHeight b h z.1) z.2) ''
    (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

noncomputable def diagonalCornerTrace (X U V : Space) (a b : ℝ) : Set Space :=
  ((fun r : ℝ => X+r • U) '' Icc a 1 ∪
    diagonalCapPoint X U V a b '' Icc (0:ℝ) 1) ∪
    (fun r : ℝ => X+r • V) '' Icc b 1

theorem linearCapHeight_bounds {a h t : ℝ} (ha : h≤a)
    (ht : t∈Icc (0:ℝ) 1) : h≤linearCapHeight a h t ∧ linearCapHeight a h t≤a := by
  dsimp [linearCapHeight]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ha)]

theorem linearCapHeight_mono {a h s t : ℝ} (ha : h≤a) (st : s≤t) :
    linearCapHeight a h t≤linearCapHeight a h s := by
  dsimp [linearCapHeight]
  nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr ha)]

theorem linearCapHeight_relative_step {a h s t : ℝ} (hp : 0<h) (ha : h≤a)
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) (st : s≤t) :
    |linearCapHeight a h t/linearCapHeight a h s-1|≤(t-s)*((a-h)/h) := by
  have lo := (linearCapHeight_bounds ha hs).1
  have sp : 0<linearCapHeight a h s := hp.trans_le lo
  have order := linearCapHeight_mono ha st
  have ratio : linearCapHeight a h t/linearCapHeight a h s≤1 :=
    (div_le_one sp).mpr order
  rw [abs_of_nonpos (sub_nonpos.mpr ratio)]
  have diff : -(linearCapHeight a h t/linearCapHeight a h s-1)=
      ((t-s)*(a-h))/linearCapHeight a h s := by
    field_simp [sp.ne']
    dsimp [linearCapHeight]
    ring
  rw [diff,←mul_div_assoc]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr ha)) hp lo

theorem diagonalCapSweep_compact (X U V : Space) (a b h : ℝ) :
    IsCompact (diagonalCapSweep X U V a b h) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  dsimp [diagonalCapPoint,linearCapHeight]
  fun_prop

theorem diagonalCornerTrace_step
    (H : Space ≃ₜ Space) (X U V : Space) (p q : Space →L[ℝ] ℝ)
    (pu : p U=1) (qv : q V=1)
    (fixX : H X=X) (fixU : H (X+U)=X+U) (fixV : H (X+V)=X+V)
    (lineU : ∀r : ℝ,∃s : ℝ,H (X+r • U)=X+s • U)
    (lineV : ∀r : ℝ,∃s : ℝ,H (X+r • V)=X+s • V)
    {a b c d : ℝ} (a1 : a≤1) (b1 : b≤1)
    (cap : ∀u∈Icc (0:ℝ) 1,
      H (diagonalCapPoint X U V a b u)=diagonalCapPoint X U V c d u) :
    H '' diagonalCornerTrace X U V a b=diagonalCornerTrace X U V c d := by
  have atU : H (X+a • U)=X+c • U := by
    simpa [diagonalCapPoint] using! cap 0 (by simp)
  have atV : H (X+b • V)=X+d • V := by
    simpa [diagonalCapPoint] using! cap 1 (by simp)
  have tailU := homeomorph_axis_interval_image H X U p pu fixX fixU lineU a1
  have tailV := homeomorph_axis_interval_image H X V q qv fixX fixV lineV b1
  simp only [atU,atV,one_smul,fixU,fixV,add_sub_cancel_left,map_smul,pu,qv,
    smul_eq_mul,mul_one] at tailU tailV
  simp only [diagonalCornerTrace,image_union,tailU,tailV]
  rw [←image_comp]
  congr 2
  exact image_congr cap

theorem diagonal_corner_transport
    (X U V : Space) (p q : Space →L[ℝ] ℝ)
    (pu : p U=1) (pv : p V=0) (qu : q U=0) (qv : q V=1)
    {a b h : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    (hp : 0<h) (small : h≤min a b)
    {R : Set Space} (closed : IsClosed R)
    (inX : X∈R) (inU : X+U∈R) (inV : X+V∈R)
    (clear : Disjoint (diagonalCapSweep X U V a b h) R) :
    ∃H : Space ≃ₜ Space,
      (∀x∈R,H x=x) ∧
      H '' diagonalCornerTrace X U V a b=diagonalCornerTrace X U V h h ∧
      (∀r : ℝ,∃s : ℝ,H (X+r • U)=X+s • U) ∧
      (∀r : ℝ,∃s : ℝ,H (X+r • V)=X+s • V) := by
  let K := diagonalCapSweep X U V a b h
  obtain ⟨w,L,wl,wb,wk,wr⟩ := compact_closed_lipschitz_cutoff
    (diagonalCapSweep_compact X U V a b h) closed clear
  let CU : ℝ := ‖U‖*(‖p‖+(L:ℝ))
  let CV : ℝ := ‖V‖*(‖q‖+(L:ℝ))
  have cu0 : 0≤CU := by dsimp [CU]; positivity
  have cv0 : 0≤CV := by dsimp [CV]; positivity
  have ah : h≤a := small.trans (min_le_left ..)
  have bh : h≤b := small.trans (min_le_right ..)
  let C := (a-h)/h*CU+(b-h)/h*CV
  have c0 : 0≤C := add_nonneg
    (mul_nonneg (div_nonneg (sub_nonneg.mpr ah) hp.le) cu0)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr bh) hp.le) cv0)
  let A (t : ℝ) := linearCapHeight a h t
  let B (t : ℝ) := linearCapHeight b h t
  let S (t : ℝ) := diagonalCornerTrace X U V (A t) (B t)
  have advance {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
      (st : s≤t) (step : (t-s)*C<1) :
      ∃H : Space ≃ₜ Space,
        (∀x∈R,H x=x) ∧ H '' S s=S t ∧
        (∀r : ℝ,∃v : ℝ,H (X+r • U)=X+v • U) ∧
        (∀r : ℝ,∃v : ℝ,H (X+r • V)=X+v • V) := by
    let c := A t/A s-1
    let d := B t/B s-1
    have cb : |c|≤(t-s)*((a-h)/h) := linearCapHeight_relative_step hp ah hs ht st
    have db : |d|≤(t-s)*((b-h)/h) := linearCapHeight_relative_step hp bh hs ht st
    have numerical : |c| * CU+|d| * CV<1 := by
      have one := mul_le_mul_of_nonneg_right cb cu0
      have two := mul_le_mul_of_nonneg_right db cv0
      dsimp [C] at step
      nlinarith
    have smallStep : ‖c‖₊*‖U‖₊*(‖p‖₊+L)+‖d‖₊*‖V‖₊*(‖q‖₊+L)<1 := by
      exact_mod_cast (show |c| * ‖U‖*(‖p‖+(L:ℝ))+|d| * ‖V‖*(‖q‖+(L:ℝ))<1 by
        simpa only [CU,CV,mul_assoc] using! numerical)
    obtain ⟨H,fixed,diag,lineU,lineV⟩ := localized_diagonal_step X U V p q pu pv qu qv
      wl wb wk wr smallStep
    refine ⟨H,fixed,?_,lineU,lineV⟩
    have ap : 0<A s := hp.trans_le (linearCapHeight_bounds ah hs).1
    have bp : 0<B s := hp.trans_le (linearCapHeight_bounds bh hs).1
    have a1 : A s≤1 := (linearCapHeight_bounds ah hs).2.trans ha.2.le
    have b1 : B s≤1 := (linearCapHeight_bounds bh hs).2.trans hb.2.le
    apply diagonalCornerTrace_step H X U V p q pu qv (fixed X inX)
      (fixed (X+U) inU) (fixed (X+V) inV) lineU lineV a1 b1
    intro u hu
    have u0 : 0≤1-u := sub_nonneg.mpr hu.2
    have m0 : 0≤(1-u)*A s := mul_nonneg u0 ap.le
    have n0 : 0≤u*B s := mul_nonneg hu.1 bp.le
    have m1 : (1-u)*A s≤1 :=
      (mul_le_mul_of_nonneg_left a1 u0).trans (by linarith [hu.1])
    have n1 : u*B s≤1 :=
      (mul_le_mul_of_nonneg_left b1 hu.1).trans (by simpa using! hu.2)
    have member : X+((1-u)*A s) • U+(u*B s) • V∈K :=
      ⟨(s,u),⟨hs,hu⟩,rfl⟩
    have moved := diag ((1-u)*A s) (u*B s)
      (by rw [abs_of_nonneg m0];exact m1)
      (by rw [abs_of_nonneg n0];exact n1) member
    have ce : (1+c)*((1-u)*A s)=(1-u)*A t := by
      dsimp [c]; field_simp [ap.ne'] <;> ring
    have de : (1+d)*(u*B s)=u*B t := by
      dsimp [d]; field_simp [bp.ne'] <;> ring
    simpa only [diagonalCapPoint,ce,de] using! moved
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  have np : 0<(N:ℝ) := by linarith
  have step : (1/(N:ℝ))*C<1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one np]
    linarith
  let time (n : ℕ) := (n:ℝ)/(N:ℝ)
  have tn (n : ℕ) (hn : n≤N) : time n∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_one np).mpr (by exact_mod_cast hn)⟩
  have chain (n : ℕ) (hn : n≤N) :
      ∃H : Space ≃ₜ Space,
        (∀x∈R,H x=x) ∧ H '' S 0=S (time n) ∧
        (∀r : ℝ,∃v : ℝ,H (X+r • U)=X+v • U) ∧
        (∀r : ℝ,∃v : ℝ,H (X+r • V)=X+v • V) := by
    induction n with
    | zero =>
      refine ⟨Homeomorph.refl Space,fun _ _ => rfl,?_,fun r => ⟨r,rfl⟩,fun r => ⟨r,rfl⟩⟩
      simp [time]
    | succ n ih =>
      obtain ⟨F,fr,fs,fu,fv⟩ := ih (Nat.le_of_succ_le hn)
      have st : time n≤time (n+1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) np.le
      have size : (time (n+1)-time n)*C<1 := by
        simpa [time,Nat.cast_succ,add_div] using! step
      obtain ⟨G,gr,gs,gu,gv⟩ := advance (tn n (Nat.le_of_succ_le hn)) (tn (n+1) hn) st size
      refine ⟨F.trans G,?_,?_,?_,?_⟩
      · intro x hx
        change G (F x)=x
        rw [fr x hx,gr x hx]
      · change (⇑G ∘ ⇑F) '' S 0=S (time (n+1))
        rw [image_comp,fs,gs]
      · intro r
        obtain ⟨v,hv⟩ := fu r
        obtain ⟨s,hs⟩ := gu v
        exact ⟨s,by change G (F (X+r • U))=X+s • U; rw [hv,hs]⟩
      · intro r
        obtain ⟨v,hv⟩ := fv r
        obtain ⟨s,hs⟩ := gv v
        exact ⟨s,by change G (F (X+r • V))=X+s • V; rw [hv,hs]⟩
  simpa [S,A,B,linearCapHeight,time,np.ne'] using! chain N le_rfl

end
end Trefoil.Tangle
