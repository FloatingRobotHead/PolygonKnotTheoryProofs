import TrexagonCompat
import Trefoil.PrescribedBandTrim
import Trefoil.BandLongitudinalSlide
import Mathlib.Topology.UrysohnsLemma

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology Diagram.TwoStrand
open scoped Topology
noncomputable section
open private slide slide_lo slide_hi slide_pos slide_cont slide_inv slide_mono from Trefoil.BandLongitudinalSlide

private theorem slide_same {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) (z : ℝ) : slide v v z=z := by
  rcases le_total z 0 with h|h
  · exact slide_lo hv h
  · rw [slide_pos h,rayMap_id hv.1 hv.2.le]

private theorem fiber_slide {d a : ℝ} (hd : 0<d) (ha : 0<a)
    (f : C(ℂ,ℝ)) (bound : ∀ y, f y∈Ico (0:ℝ) a) :
    ∃ H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ),
      (∀ p, (H p).2=p.2) ∧ (∀ y, StrictMono (fun z => (H (z,y)).1)) ∧
      (∀ y, (H (0,y)).1=f y) ∧
      ∀ p, p.1≤-d ∨ a≤p.1 ∨ f p.2=0 → H p=p := by
  let A := axial (-d) a (by linarith)
  let v := d/(a+d)
  let m (y : ℂ) := (f y+d)/(a+d)
  have ap : 0<a+d := add_pos ha hd
  have hv : v∈Ioo (0:ℝ) 1 := ⟨div_pos hd ap,(div_lt_one ap).2 (by linarith)⟩
  have hm (y : ℂ) : m y∈Ioo (0:ℝ) 1 := by
    exact ⟨div_pos (by linarith [(bound y).1]) ap,(div_lt_one ap).2 (by linarith [(bound y).2])⟩
  have cm : Continuous m := (f.continuous.add continuous_const).div_const _
  let G : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
    { toFun := fun p => (slide v (m p.2) p.1,p.2)
      invFun := fun p => (slide (m p.2) v p.1,p.2)
      left_inv := fun p => Prod.ext (slide_inv hv (hm _) _) rfl
      right_inv := fun p => Prod.ext (slide_inv (hm _) hv _) rfl
      continuous_toFun := (slide_cont continuous_const (cm.comp continuous_snd) continuous_fst
        (fun _ => hv) (fun p => hm p.2)).prodMk continuous_snd
      continuous_invFun := (slide_cont (cm.comp continuous_snd) continuous_const continuous_fst
        (fun p => hm p.2) (fun _ => hv)).prodMk continuous_snd }
  let H := A.symm.trans (G.trans A)
  have value (z : ℝ) (y : ℂ) :
      (H (z,y)).1= -d+(a+d)*slide v (m y) ((z+d)/(a+d)) := by
    change -d+(a- -d)*slide v (m y) ((z- -d)/(a- -d))=_
    simp
  refine ⟨H,fun _ => rfl,?_,?_,?_⟩
  · intro y x z hx
    simp only [value]
    exact add_lt_add_right (mul_lt_mul_of_pos_left ((slide_mono hv (hm y)) (div_lt_div_of_pos_right
      (add_lt_add_left hx d) ap)) ap) _
  · intro y
    rw [value,zero_add]
    change -d+(a+d)*slide v (m y) v=_
    rw [slide_pos hv.1.le,(rayMap_marks hv.1 hv.2.le (fun h => (hv.2.ne h).elim)).1]
    dsimp [m]; field_simp <;> ring
  · rintro ⟨z,y⟩ h
    refine Prod.ext ?_ rfl
    rw [value]
    have eq : slide v (m y) ((z+d)/(a+d))=(z+d)/(a+d) := by
      rcases h with lo|hi|same
      · exact slide_lo hv (div_nonpos_of_nonpos_of_nonneg (by change z≤-d at lo; linarith) ap.le)
      · exact slide_hi hv ((one_le_div ap).2 (by change a≤z at hi; linarith))
      · change f y=0 at same
        rw [show m y=v by simp [m,v,same],slide_same hv]
    rw [eq]; field_simp <;> ring

theorem compress_wing {a : ℝ} (ha : 0<a) {Y : Set ℂ} (compact : IsCompact Y)
    {V F : Set (ℝ × ℂ)} (op : IsOpen V) (closed : IsClosed F)
    (inner : ∀ y∈Y, (a,y)∈V)
    (protect : ∀ y∈Y, (∃ z∈Icc (0:ℝ) a, (z,y)∈F) → ∀ z∈Icc (0:ℝ) a, (z,y)∈V) :
    ∃ H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ), (∀ p∈F, H p=p) ∧
      (∀ p, a≤p.1 → H p=p) ∧
      (∀ p, (H p).2=p.2) ∧
      (∀ z∈Icc (0:ℝ) a, ∀ y∈Y, (H (z,y)).1∈Icc (0:ℝ) a ∧ H (z,y)∈V) := by
  let bad := Prod.snd '' ((Icc (0:ℝ) a ×ˢ Y) ∩ Vᶜ)
  have cb : IsCompact bad := ((isCompact_Icc.prod compact).inter_right op.isClosed_compl).image continuous_snd
  have safe : Icc (0:ℝ) a ×ˢ bad ⊆ Fᶜ := by
    rintro ⟨z,y⟩ ⟨hz,⟨⟨t,w⟩,⟨⟨ht,hw⟩,miss⟩,rfl⟩⟩ on
    exact miss (protect w hw ⟨z,hz,on⟩ t ht)
  obtain ⟨Z,W,oz,ow,hz,hw,avoid⟩ := generalized_tube_lemma isCompact_Icc cb closed.isOpen_compl safe
  obtain ⟨d,hd,room⟩ := Metric.isOpen_iff.mp oz 0 (hz ⟨le_rfl,ha.le⟩)
  obtain ⟨Z',_,oz',_,near,wy,inside⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=a)) compact op (by rintro ⟨z,y⟩ ⟨rfl,hy⟩; exact inner y hy)
  obtain ⟨ε,he,cap⟩ := Metric.isOpen_iff.mp oz' a (near (mem_singleton _))
  let t := a-min (a/2) (ε/2)
  have ht : t∈Ico (0:ℝ) a := by
    have pos := lt_min (show 0<a/2 by linarith) (show 0<ε/2 by linarith)
    have le := min_le_left (a/2) (ε/2)
    constructor <;> dsimp [t] <;> linarith
  have bandSafe (z : ℝ) (low : t≤z) (high : z≤a) (y : ℂ) (hy : y∈Y) : (z,y)∈V := by
    apply inside ⟨cap ?_,wy hy⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr high)]
    have ub := min_le_right (a/2) (ε/2)
    dsimp [t] at low
    linarith
  obtain ⟨w,off,on,wb⟩ := exists_continuous_zero_one_of_isClosed ow.isClosed_compl cb.isClosed
    (disjoint_left.mpr (fun _ out member => out (hw member)))
  let f : C(ℂ,ℝ) := ⟨fun y => w y*t,w.continuous.mul continuous_const⟩
  have fb (y : ℂ) : f y∈Ico (0:ℝ) a :=
    ⟨mul_nonneg (wb y).1 ht.1,(mul_le_of_le_one_left ht.1 (wb y).2).trans_lt ht.2⟩
  obtain ⟨H,snd,mono,mark,fixed⟩ := fiber_slide (show 0<d/2 by linarith) ha f fb
  have fixEnd (y : ℂ) : (H (a,y)).1=a := congrArg Prod.fst (fixed (a,y) (.inr (.inl le_rfl)))
  refine ⟨H,?_,fun p above => fixed p (.inr (.inl above)),snd,?_⟩
  · rintro ⟨z,y⟩ member
    apply fixed
    by_cases lo : z≤-(d/2)
    · exact .inl lo
    by_cases hi : a≤z
    · exact .inr (.inl hi)
    right; right
    have nz : z∈Z := by
      by_cases pos : 0≤z
      · exact hz ⟨pos,le_of_not_ge hi⟩
      · apply room
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos (le_of_not_ge pos)]
        linarith
    have out : y∈Wᶜ := fun mem => (avoid ⟨nz,mem⟩) member
    change w y*t=0
    rw [show w y=0 from off out,zero_mul]
  · intro z zrange y hy
    let h := (H (z,y)).1
    have lo : f y≤h := (mark y) ▸ (mono y).monotone zrange.1
    have hi : h≤a := (fixEnd y) ▸ (mono y).monotone zrange.2
    have good : h∈Icc (0:ℝ) a := ⟨(fb y).1.trans lo,hi⟩
    refine ⟨good,?_⟩
    have coord : H (z,y)=(h,y) := Prod.ext rfl (snd _)
    rw [coord]
    by_cases hyb : y∈bad
    · apply bandSafe h _ hi y hy
      have eq : f y=t := by change w y*t=t; rw [show w y=1 from on hyb,one_mul]
      exact eq ▸ lo
    · by_contra outside
      exact hyb ⟨(h,y),⟨⟨good,hy⟩,outside⟩,rfl⟩

end
end Trefoil.Tangle.BandTrim
