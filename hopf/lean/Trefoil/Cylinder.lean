import TrexagonCompat
import Trefoil.Statement
import Mathlib.Topology.Homeomorph.Lemmas

namespace Trefoil.Cylinder
open Set Metric

noncomputable abbrev Disk := closedBall (0 : ℂ) 1

private theorem disk_norm (x : Disk) : ‖(x:ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using! x.property

private noncomputable def push {p : ℂ} (hp : ‖p‖ < 1) (x : Disk) : Disk :=
  ⟨(x:ℂ) + (1-‖(x:ℂ)‖) • p, by
    rw [mem_closedBall, dist_zero_right]
    have hx := disk_norm x
    calc
      _ ≤ ‖(x:ℂ)‖ + ‖(1-‖(x:ℂ)‖) • p‖ := norm_add_le ..
      _ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hp.le)]⟩

private theorem push_bijective {p : ℂ} (hp : ‖p‖ < 1) : Function.Bijective (push hp) := by
  constructor
  · intro x y he
    have eq : (x:ℂ) - (y:ℂ) = (‖(x:ℂ)‖-‖(y:ℂ)‖) • p := by
      have e := congrArg Subtype.val he
      change (x:ℂ)+(1-‖(x:ℂ)‖) • p = (y:ℂ)+(1-‖(y:ℂ)‖) • p at e
      rw [sub_smul]; simp only [sub_smul, one_smul] at e
      linear_combination (norm := abel) e
    apply Subtype.ext
    by_contra hne
    have hn : 0 < ‖(x:ℂ)-(y:ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have bound := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (x:ℂ) (y:ℂ)) (norm_nonneg p)
    have e := congrArg norm eq
    rw [norm_smul, Real.norm_eq_abs] at e
    nlinarith [mul_pos hn (sub_pos.mpr hp)]
  · intro y
    let f (t : ℝ) := t + ‖(y:ℂ) - t • p‖ - 1
    have hcont : Continuous f := by dsimp [f]; fun_prop
    have hzero : f 0 ≤ 0 := by simpa [f] using! sub_nonpos.mpr (disk_norm y)
    have hone : 0 ≤ f 1 := by simp [f]
    obtain ⟨t,ht,h⟩ := intermediate_value_Icc (f := f) zero_le_one hcont.continuousOn
      (show 0 ∈ Icc (f 0) (f 1) from ⟨hzero,hone⟩)
    change t + ‖(y:ℂ)-t • p‖ - 1 = 0 at h
    have ht' : t = 1-‖(y:ℂ)-t • p‖ := by linarith
    refine ⟨⟨(y:ℂ)-t • p, by rw [mem_closedBall, dist_zero_right]; linarith [ht.1]⟩, ?_⟩
    apply Subtype.ext
    change (y:ℂ)-t • p + (1-‖(y:ℂ)-t • p‖) • p = (y:ℂ)
    rw [← ht']; abel

private noncomputable def fiberPush {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (p : C(B,ℂ)) (hp : ∀ b, ‖p b‖ < 1) : B × Disk ≃ₜ B × Disk := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  let f (z : B × Disk) := (z.1, push (hp z.1) z.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨b,x⟩ ⟨c,y⟩ h
      have e : b=c := congrArg Prod.fst h
      subst c
      exact Prod.ext rfl ((push_bijective (hp b)).1 (congrArg Prod.snd h))
    · rintro ⟨b,y⟩
      obtain ⟨x,hx⟩ := (push_bijective (hp b)).2 y
      exact ⟨(b,x),Prod.ext rfl hx⟩
  let e := Equiv.ofBijective f hf
  have hc : Continuous e := by
    change Continuous f
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    change Continuous (fun z : B × Disk => (z.2:ℂ) + (1-‖(z.2:ℂ)‖) • p z.1)
    fun_prop
  exact hc.homeoOfEquivCompactToT2

theorem transport_graph {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (p q : C(B,ℂ)) (hp : ∀ b, ‖p b‖ < 1) (hq : ∀ b, ‖q b‖ < 1) :
    ∃ H : B × Disk ≃ₜ B × Disk, (∀ z, (H z).1 = z.1) ∧
      (∀ (b : B) (x : Disk), (x:ℂ) = p b → ((H (b,x)).2:ℂ) = q b) ∧
      (∀ (b : B) (x : Disk), ‖(x:ℂ)‖ = 1 → H (b,x) = (b,x)) ∧
      (∀ (b : B) (x : Disk), p b = q b → H (b,x) = (b,x)) := by
  let F := fiberPush p hp
  let G := fiberPush q hq
  let H := F.symm.trans G
  have Fval (b : B) (x : Disk) : F (b,x) = (b,push (hp b) x) := rfl
  have Gval (b : B) (x : Disk) : G (b,x) = (b,push (hq b) x) := rfl
  have mapF (z : B × Disk) : H (F z) = G z := by simp [H]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨⟨b,x⟩,rfl⟩ := F.surjective z
    rw [mapF,Fval,Gval]
  · intro b x hx
    let o : Disk := ⟨0, by simp⟩
    have start : F (b,o) = (b,x) := by
      rw [Fval]; refine Prod.ext rfl ?_; apply Subtype.ext; simp [push,o,hx]
    rw [← start,mapF,Gval]; simp [push,o]
  · intro b x hx
    have fx : F (b,x) = (b,x) := by
      rw [Fval]; refine Prod.ext rfl ?_; apply Subtype.ext; simp [push,hx]
    calc
      _ = H (F (b,x)) := by rw [fx]
      _ = G (b,x) := mapF _
      _ = _ := by rw [Gval]; refine Prod.ext rfl ?_; apply Subtype.ext; simp [push,hx]
  · intro b x he
    obtain ⟨y,hy⟩ := (push_bijective (hp b)).surjective x
    have fx : F (b,y) = (b,x) := by rw [Fval,hy]
    rw [← fx,mapF,Fval,Gval]
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change (y:ℂ) + (1-‖(y:ℂ)‖) • q b = (y:ℂ) + (1-‖(y:ℂ)‖) • p b
    rw [he]

theorem graph_isotopy {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f g : C(Z,ℂ)) (hf : ∀ z, ‖f z‖ < 1) (hg : ∀ z, ‖g z‖ < 1) :
    ∃ H : (Time × Z) × Disk ≃ₜ (Time × Z) × Disk,
      (∀ v, (H v).1 = v.1) ∧
      (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
      (∀ (z : Z) (x : Disk), (x:ℂ) = f z → ((H ((1,z),x)).2:ℂ) = g z) ∧
      (∀ t z (x : Disk), ‖(x:ℂ)‖ = 1 → H ((t,z),x) = ((t,z),x)) ∧
      (∀ t z x, f z = g z → H ((t,z),x) = ((t,z),x)) := by
  let p : C(Time × Z,ℂ) := ⟨fun v => f v.2, f.continuous.comp continuous_snd⟩
  let q : C(Time × Z,ℂ) := ⟨fun v => (1-(v.1:ℝ)) • f v.2 + (v.1:ℝ) • g v.2, by fun_prop⟩
  have hq (v : Time × Z) : ‖q v‖ < 1 := by
    obtain ⟨t,z⟩ := v
    have h₀ := t.property.1
    have h₁ := t.property.2
    let M := max ‖f z‖ ‖g z‖
    calc
      ‖q (t,z)‖ ≤ ‖(1-(t:ℝ)) • f z‖ + ‖(t:ℝ) • g z‖ := norm_add_le ..
      _ ≤ (1-(t:ℝ))*M + (t:ℝ)*M := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg h₀]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr h₁))
          (mul_le_mul_of_nonneg_left (le_max_right ..) h₀)
      _ = M := by ring
      _ < 1 := max_lt (hf z) (hg z)
  obtain ⟨H,level,moves,rim,fixed⟩ := transport_graph p q (fun v => hf v.2) hq
  refine ⟨H,level,?_,?_,fun t z => rim (t,z),?_⟩
  · intro z x
    apply fixed
    simp [p,q]
  · intro z x hx
    simpa [q] using! moves (1,z) x hx
  · intro t z x same
    apply fixed
    change f z = (1-(t:ℝ)) • f z + (t:ℝ) • g z
    rw [same, ← add_smul, sub_add_cancel, one_smul]

end Trefoil.Cylinder
