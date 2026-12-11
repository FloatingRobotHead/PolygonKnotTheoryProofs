import TrexagonCompat
import AlignedRemoteClearance

namespace Trefoil.AlignedCut
open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem remote_source_arcs {K : ℝ → E} {a t cut lo hi p : ℝ}
    (cont : Continuous K) (at' : a<t) (inj : InjOn K (Icc a t))
    (before : lo < cut) (after : cut < hi) (al : a ≤ lo) (ht : hi ≤ t)
    (H : E →ₗ[ℝ] ℝ) (hd : 0 < H (K a-K t))
    (support : ∀ s ∈ Icc a t, H (K s-K t) ≤ H (K a-K t))
    (order : Aligned (fun u => K ((1-u)*t+u*a)-K t) (K a-K t))
    (hp : p ∈ Ioo (0:ℝ) 1) (hit : K cut-K t = p • (K a-K t)) :
    ∃ ε>0, ∀ᶠ b in 𝓝 t,
      Disjoint (cthickening ε (axisPart (K a-K t) 0 p))
        ((fun s => K s-K t) '' Icc a lo) ∧
      Disjoint (sweep (K b-K t) ((fun s => K s-K t) '' Icc hi b))
        (cthickening ε (axisPart (K a-K t) p 1)) := by
  let time (v : ℝ) := (1-v)*t+v*a
  let rev (s : ℝ) := (t-s)/(t-a)
  let f (v : ℝ) := K (time v)-K t
  have gap := sub_pos.mpr at'
  have mono : StrictAnti rev := by
    intro x y lt
    apply (div_lt_div_iff_of_pos_right gap).mpr
    linarith
  have undo (s : ℝ) : time (rev s) = s := by
    dsimp [time,rev]; field_simp [gap.ne'] <;> ring
  have rt : rev t = 0 := by simp [rev]
  have ra : rev a = 1 := by simp [rev,gap.ne']
  have normTime (s : ℝ) (s0 : a ≤ s) (s1 : s ≤ t) : rev s ∈ Icc (0:ℝ) 1 := by
    rw [←rt,←ra]; exact ⟨mono.antitone s1,mono.antitone s0⟩
  have trange (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : time w ∈ Icc a t := by
    dsimp [time]; constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) gap.le]
    · nlinarith [mul_nonneg hw.1 gap.le]
  have cf : Continuous f := by
    exact (cont.comp (show Continuous time by dsimp [time]; fun_prop)).sub continuous_const
  have fi : InjOn f (Icc (0:ℝ) 1) := by
    intro x hx y hy eq
    have tm := inj (trange x hx) (trange y hy) (sub_left_inj.mp eq)
    change (1-x)*t+x*a=(1-y)*t+y*a at tm
    rcases lt_trichotomy x y with less|same|more
    · nlinarith [mul_pos (sub_pos.mpr less) gap]
    · exact same
    · nlinarith [mul_pos (sub_pos.mpr more) gap]
  have ui := normTime cut (al.trans before.le) (after.le.trans ht)
  have active : f (rev cut) = p • (K a-K t) := by simpa only [f,undo] using! hit
  have atZero : f 0 = 0 := by simp [f,time]
  obtain ⟨ε,ep,η,et,margin⟩ := moving_remote_arc_clearance cf atZero fi H hd
    (fun w hw => support _ (trange w hw)) order ui hp active
    (normTime hi (al.trans (before.trans after).le) ht).1 (mono after) (mono before)
  have cr : Continuous rev := by dsimp [rev]; fun_prop
  have near : ∀ᶠ b in 𝓝 t, |rev b| < η :=
    cr.abs.continuousAt.eventually_lt continuousAt_const (by simpa [rt] using! et)
  refine ⟨ε,ep,?_⟩
  filter_upwards [near] with b hb
  obtain ⟨left,right⟩ := margin (rev b) hb
  have fb : f (rev b) = K b-K t := by simp only [f,undo]
  rw [fb] at right
  refine ⟨left.mono_right ?_,right.mono_left ?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨rev s,⟨mono.antitone hs.2,ra ▸ mono.antitone hs.1⟩,?_⟩
    simp only [f,undo]
  · rintro _ ⟨u,hu,_,⟨s,hs,rfl⟩,rfl⟩
    refine ⟨u,hu,K s-K t,⟨rev s,⟨mono.antitone hs.2,mono.antitone hs.1⟩,?_⟩,rfl⟩
    simp only [f,undo]

end Trefoil.AlignedCut
