import TrexagonCompat
import TrexagonDirectAlignedFanAlgebra
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Trexagon.FanClearance
open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def mix (u v : E) (s : ℝ) : E := (1-s) • u + s • v

noncomputable def corner (x a p : E) (m n : ℝ) : Set E :=
  (mix x a '' Icc m 1 ∪ mix (mix x a m) (mix x p n) '' Icc 0 1) ∪
    mix x p '' Icc n 1

def cone (b : E) (s : Set E) : Set E :=
  {y | ∃ u ∈ Icc (0:ℝ) 1, ∃ x ∈ s, y = mix b x u}

def AffineTest (f : E → ℝ) : Prop :=
  ∀ x y u, f (mix x y u) = (1-u)*f x+u*f y

private theorem based_affine (D : E →ₗ[ℝ] ℝ) (a : E) :
    AffineTest (fun y => D y - D a) := by
  intro x y u
  simp only [mix, map_add, map_smul, smul_eq_mul]
  ring

private theorem combine_affine {f g : E → ℝ} (hf : AffineTest f)
    (hg : AffineTest g) (c d : ℝ) : AffineTest (fun z => f z + c*g z + d) := by
  intro x y u
  dsimp only
  rw [hf,hg]
  ring

theorem tests_of_ordered_fan (N D : E →ₗ[ℝ] ℝ) (k : ℝ → E)
    {a b : E} {lo l r hi u w : ℝ}
    (window : lo ≤ l ∧ l < r ∧ r ≤ hi)
    (depth : ∀ s ∈ Icc lo hi, 0 < D (k s) - D a)
    (order : StrictMonoOn (fun s => (N (k s)-N a)/(D (k s)-D a)) (Icc lo hi))
    (hu : u ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (crossing : mix (k l) (k r) u = mix a b w) :
    let x := mix (k l) (k r) u
    ∃ f g : E → ℝ, AffineTest f ∧ AffineTest g ∧
      f a = 0 ∧ f b = 0 ∧ f x = 0 ∧
      (∀ s ∈ Icc lo l, f (k s) < 0) ∧ (∀ s ∈ Icc r hi, 0 < f (k s)) ∧
      g x = 0 ∧ g a < 0 ∧ g (k l) < 0 ∧ 0 < g b ∧ 0 < g (k r) := by
  let x := mix (k l) (k r) u
  let n := fun y => N y-N a
  let d := fun y => D y-D a
  have an : AffineTest n := based_affine N a
  have ad : AffineTest d := based_affine D a
  have da : d a=0 := sub_self _
  have na : n a=0 := sub_self _
  have hl : l∈Icc lo hi := ⟨window.1,window.2.1.le.trans window.2.2⟩
  have hr : r∈Icc lo hi := ⟨window.1.trans window.2.1.le,window.2.2⟩
  have dl : 0<d (k l) := depth l hl
  have dr : 0<d (k r) := depth r hr
  have dx : 0<d x := by
    dsimp only [x]
    rw [ad]
    exact add_pos (mul_pos (sub_pos.mpr hu.2) dl) (mul_pos hu.1 dr)
  have chord (q : E → ℝ) (aff : AffineTest q) (atA : q a=0) :
      (1-u)*q (k l)+u*q (k r)=w*q b := by
    calc
      _ = q (mix (k l) (k r) u) := (aff _ _ u).symm
      _ = q (mix a b w) := congrArg q crossing
      _ = w*q b := by rw [aff,atA,mul_zero,zero_add]
  obtain ⟨db,lower,upper⟩ := Trefoil.OneHole.Extraction.DirectAligned.return_slope_between
    dl dr (order hl hr window.2.1) hu.1 hu.2 hw.1 (chord d ad da) (chord n an na)
  let h := n b / d b
  let f := fun y => n y + (-h)*d y + 0
  have af : AffineTest f := combine_affine an ad (-h) 0
  have fa : f a=0 := by simp [f,na,da]
  have fb : f b=0 := by
    dsimp only [f,h]; rw [neg_mul,div_mul_cancel₀ _ db.ne']; ring
  have fx : f x=0 := by
    change f (mix (k l) (k r) u)=0
    rw [crossing,af,fa,fb]; ring
  have signs (s : ℝ) (hs : s∈Icc lo hi) :=
    Trefoil.OneHole.Extraction.DirectAligned.fan_separator_signs
      (n:=n (k s)) (depth s hs) lower upper
  have low (s : ℝ) (hs : s∈Icc lo l) : f (k s)<0 := by
    have ins : s ∈ Icc lo hi := ⟨hs.1,hs.2.trans hl.2⟩
    simpa only [f,h,d,neg_mul,add_zero,sub_eq_add_neg] using!
      (signs s ins).1 (order.monotoneOn ins hl hs.2)
  have high (s : ℝ) (hs : s∈Icc r hi) : 0<f (k s) := by
    have ins : s ∈ Icc lo hi := ⟨hr.1.trans hs.1,hs.2⟩
    simpa only [f,h,d,neg_mul,add_zero,sub_eq_add_neg] using!
      (signs s ins).2 (order.monotoneOn hr ins hs.1)
  have fl := low l (right_mem_Icc.mpr window.1)
  let c := (d x - d (k l) - 1) / f (k l)
  let g := fun y => d y + c*f y + (-d x)
  have ag : AffineTest g := combine_affine ad af c (-d x)
  have gx : g x=0 := by simp [g,fx]
  have ga : g a<0 := by simpa [g,fa,da] using! dx
  have gp : g (k l) = -1 := by
    dsimp only [g,c]; rw [div_mul_cancel₀ _ fl.ne]; ring
  have gb : 0<g b := by
    have e : g (mix a b w)=0 := crossing ▸ gx
    rw [ag] at e
    by_contra! no
    linarith only [e,mul_neg_of_pos_of_neg (sub_pos.mpr hw.2) ga,
      mul_nonpos_of_nonneg_of_nonpos hw.1.le no]
  have gq : 0 < g (k r) := by
    have e := (ag _ _ u).symm.trans gx
    rw [gp] at e
    by_contra! no
    linarith only [e,hu.2,mul_nonpos_of_nonneg_of_nonpos hu.1.le no]
  exact ⟨f,g,af,ag,fa,fb,fx,low,high,gx,ga,by linarith [gp],gb,gq⟩

private theorem corner_pos {x a p : E} {m n : ℝ} {g : E → ℝ}
    (ag : AffineTest g) (gx : g x=0) (ga : 0<g a) (gp : 0<g p)
    (hm : 0<m) (hn : 0<n) : ∀ y ∈ corner x a p m n, 0<g y := by
  have side (q : E) (gq : 0<g q) (s : ℝ) (hs : 0<s) :
      0<g (mix x q s) := by rw [ag,gx,mul_zero,zero_add]; exact mul_pos hs gq
  rintro _ ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
  · exact side a ga s (hm.trans_le hs.1)
  · rw [ag]
    have left := side a ga m hm
    have right := side p gp n hn
    rcases eq_or_lt_of_le hs.1 with eq|pos
    · simpa [←eq] using! left
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) left.le) (mul_pos pos right)
  · exact side p gp s (hn.trans_le hs.1)

private theorem corner_nonneg {x a p : E} {m n : ℝ} {f : E → ℝ}
    (af : AffineTest f) (fx : f x=0) (fa : f a=0) (fp : 0≤f p)
    (hm : 0≤m) (hn : 0≤n) : ∀ y ∈ corner x a p m n, 0≤f y := by
  have side (q : E) (hq : 0≤f q) (s : ℝ) (hs : 0≤s) :
      0≤f (mix x q s) := by rw [af,fx,mul_zero,zero_add]; exact mul_nonneg hs hq
  rintro _ ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
  · exact side a fa.ge s (hm.trans hs.1)
  · rw [af]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (side a fa.ge m hm))
      (mul_nonneg hs.1 (side p fp n hn))
  · exact side p fp s (hn.trans hs.1)

private theorem neg_test {f : E → ℝ} (af : AffineTest f) : AffineTest (fun y => -f y) := by
  intro x y s
  dsimp only
  rw [af]
  ring

theorem local_clearances {a b p q x : E} {m n m' n' : ℝ} {early late : Set E}
    {f g : E → ℝ} (af : AffineTest f) (ag : AffineTest g)
    (fa : f a=0) (fb : f b=0) (fx : f x=0) (fp : f p<0) (fq : 0<f q)
    (gx : g x=0) (ga : g a<0) (gp : g p<0) (gb : 0<g b) (gq : 0<g q)
    (em : 0<m) (en : 0<n) (lm : 0<m') (ln : 0<n')
    (he : ∀ y ∈ early, f y<0) (hl : ∀ y ∈ late, 0<f y) :
    let C := corner x a p m n
    let C' := corner x b q m' n'
    Disjoint (cone b C') (early ∪ mix a p '' Icc 0 1) ∧
      Disjoint (cone b (late ∪ mix b q '' Icc 0 1)) C ∧ Disjoint (cone b C') C := by
  have ep := corner_pos (x:=x) (neg_test ag) (by simp [gx]) (neg_pos.mpr ga) (neg_pos.mpr gp) em en
  have ew := corner_nonneg (x:=x) (a:=a) (neg_test af) (by simp [fx]) (by simp [fa]) (neg_nonneg.mpr fp.le) em.le en.le
  have lp := corner_pos ag gx gb gq lm ln
  have lw := corner_nonneg af fx fb fq.le lm.le ln.le
  have bmix (y : E) (s : ℝ) : f (mix b y s)=s*f y := by rw [af,fb,mul_zero,zero_add]
  have positive (y) (hy : y∈cone b (corner x b q m' n')) : 0<g y := by
    rcases hy with ⟨s,hs,z,hz,rfl⟩
    rw [ag]
    rcases eq_or_lt_of_le hs.1 with eq|pos
    · simpa [←eq] using! gb
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) gb.le) (mul_pos pos (lp z hz))
  constructor
  · apply Set.disjoint_left.mpr
    intro y hc h
    have nonneg : 0≤f y := by
      rcases hc with ⟨s,hs,z,hz,rfl⟩
      rw [bmix]; exact mul_nonneg hs.1 (lw z hz)
    rcases h with h|⟨s,hs,rfl⟩
    · exact not_lt_of_ge nonneg (he _ h)
    · rcases eq_or_lt_of_le hs.1 with eq|pos
      · have atA : mix a p s=a := by simp [mix,←eq]
        exact (lt_asymm ga (atA ▸ positive _ hc))
      · rw [af,fa,mul_zero,zero_add] at nonneg
        exact not_lt_of_ge nonneg (mul_neg_of_pos_of_neg pos fp)
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,y,hy,rfl⟩ hc
    have gneg : g (mix b y s)<0 := neg_pos.mp (ep _ hc)
    have fle : f (mix b y s)≤0 := neg_nonneg.mp (ew _ hc)
    rw [bmix] at fle
    rcases eq_or_lt_of_le hs.1 with eq|pos
    · exact lt_asymm gb (by simpa [mix,←eq] using! gneg)
    · rcases hy with h|⟨v,hv,rfl⟩
      · exact not_lt_of_ge fle (mul_pos pos (hl _ h))
      · rcases eq_or_lt_of_le hv.1 with eq|vpos
        · have e : mix b (mix b q v) s=b := by
            simp only [mix,←eq,sub_zero,one_smul,zero_smul,add_zero]
            rw [←add_smul,sub_add_cancel,one_smul]
          exact lt_asymm gb (e ▸ gneg)
        · rw [bmix] at fle
          exact not_lt_of_ge fle (mul_pos pos (mul_pos vpos fq))
  · exact Set.disjoint_left.mpr (fun _ hc hearly => lt_asymm (positive _ hc) (neg_pos.mp (ep _ hearly)))

end Trexagon.FanClearance
