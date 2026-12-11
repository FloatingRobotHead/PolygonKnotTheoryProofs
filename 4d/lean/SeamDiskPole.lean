import UnusedDiskPole
import PartialTreeAlignment
import Mathlib.Analysis.Calculus.Deriv.Inverse
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric
open scoped ContDiff
noncomputable section

/-- Compactness transfers a condition near every preimage of a seam to one
ambient neighborhood of that seam point, for the entire image of the loop. -/
theorem seam_trace_germ {f : ℝ→P} (cont : ContinuousOn f (Icc 0 1)) {x : P}
    (onlySeam : ∀ t∈Icc (0:ℝ) 1, f t=x → t=0 ∨ t=1) {P₀ : P→Prop}
    (lo : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] 0, P₀ (f t)) (hi : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] 1, P₀ (f t)) :
    ∀ᶠ y in 𝓝 x, y∈f '' Icc 0 1 → P₀ y := by
  have localOpen {z : ℝ} (h : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] z, P₀ (f t)) :
      ∃ A : Set ℝ, IsOpen A ∧ z∈A ∧ A ∩ Icc 0 1 ⊆ {t | P₀ (f t)} := by
    obtain ⟨a,m,inc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
    obtain ⟨A,sub,op,mem⟩ := _root_.mem_nhds_iff.mp m
    exact ⟨A,op,mem,(inter_subset_inter_left _ sub).trans inc⟩
  obtain ⟨A,ao,ia,subA⟩ := localOpen lo
  obtain ⟨B,bo,ib,subB⟩ := localOpen hi
  let K := Icc (0:ℝ) 1 \ (A∪B)
  have closed : IsClosed (f '' K) := ((isCompact_Icc.diff (ao.union bo)).image_of_continuousOn (cont.mono sdiff_subset)).isClosed
  have away : x∉f '' K := by
    rintro ⟨t,ht,eq⟩
    rcases onlySeam t ht.1 eq with rfl|rfl
    · exact ht.2 (Or.inl ia)
    · exact ht.2 (Or.inr ib)
  filter_upwards [closed.isOpen_compl.mem_nhds away] with y off
  rintro ⟨t,ht,rfl⟩
  by_cases ma : t∈A
  · exact subA ⟨ma,ht⟩
  by_cases mb : t∈B
  · exact subB ⟨mb,ht⟩
  exact (off ⟨t,⟨ht,not_or_intro ma mb⟩,rfl⟩).elim

private theorem ray_seam (f : ℝ→P) (smooth : ContDiff ℝ ∞ f) (reg : deriv f 0≠0)
    (per : Function.Periodic f 1) :
    ∃ (ray : ℝ→P) (ok : P→Prop), Continuous ray ∧ ray 0=f 0 ∧ (∀ t,0<t → ¬ok (ray t)) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ok (f t)) ∧ ∀ᶠ t in 𝓝 (1:ℝ), ok (f t) := by
  let v := deriv f 0
  have dv := (smooth.differentiable (by simp) 0).hasDerivAt
  have coeff : ∃ (q : P→ℝ) (a : ℝ) (ray : ℝ→P), HasDerivAt (q∘f) a 0 ∧ a≠0 ∧ Continuous ray ∧
      ray 0=f 0 ∧ (∀ z, q (ray z)=q (f 0)) ∧ ∀ z,0<z → ray z≠f 0 := by
    by_cases h : v.1=0
    · have nz : v.2≠0 := fun no => reg (Prod.ext h no)
      refine ⟨Prod.snd,v.2,fun z => ((f 0).1+z,(f 0).2),dv.snd,nz,by fun_prop,by simp,fun _ => rfl,?_⟩
      intro z pos eq;have a := congrArg Prod.fst eq;change (f 0).1+z=(f 0).1 at a;linarith
    · refine ⟨Prod.fst,v.1,fun z => ((f 0).1,(f 0).2+z),dv.fst,h,by fun_prop,by simp,fun _ => rfl,?_⟩
      intro z pos eq;have a := congrArg Prod.snd eq;change (f 0).2+z=(f 0).2 at a;linarith
  obtain ⟨q,a,ray,hd,nz,co,start,along,moves⟩ := coeff
  let ok := fun y => q y=q (f 0) → y=f 0
  have lo : ∀ᶠ t in 𝓝 (0:ℝ), ok (f t) := by
    have h : ∀ᶠ t in 𝓝[≠] (0:ℝ), q (f t) ≠ q (f 0) := hd.eventually_ne nz
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with t ht
    intro eq
    by_cases z : t=0
    · rw [z]
    exact (ht z eq).elim
  have at1 : Tendsto (fun t : ℝ => t-1) (𝓝 1) (𝓝 0) := by
    simpa only [sub_self] using ((show Continuous (fun t : ℝ => t-1) from by fun_prop).continuousAt (x:=1)).tendsto
  refine ⟨ray,ok,co,start,fun t pos h => moves t pos (h (along t)),lo,?_⟩
  filter_upwards [at1.eventually lo] with t ht
  simpa only [per.sub_eq] using ht
end
end KnotRemanence.MarkedPlane

namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Partial
open Set Filter Topology Metric GPVPositionedWord MarkedPlane
open scoped ContDiff
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool}
variable {D : Drawing W s} {E : Drawing V t} {r : W.chordLabels ≃ V.chordLabels} {C : TreeClock D E r}
private theorem seam_only (D : Drawing W s) (inter : ∀ q,0<D.shadow.visit q)
    {t : ℝ} (ht : t∈Icc 0 1) (eq : D.shadow.curve t=D.shadow.curve 0) : t=0 ∨ t=1 := by
  rcases ht.2.eq_or_lt with eq1|lt
  · exact Or.inr eq1
  · exact Or.inl (D.seam_fiber inter ⟨ht.1,lt⟩ eq)

theorem shared_tree_disk_with_pole (P₀ : C.Partial Finset.univ)
    (ov : V.Ordered) (term : V.Terminal) (iw : ∀ q,0<D.shadow.visit q) (iv : ∀ q,0<E.shadow.visit q)
    (lo : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] 0, P₀.H.homeomorph 1 (D.shadow.curve t)=E.shadow.curve (C.f t))
    (hi : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] 1, P₀.H.homeomorph 1 (D.shadow.curve t)=E.shadow.curve (C.f t))
    {U : Set ProjectionPlane} (uo : IsOpen U) (tree : E.forest Finset.univ ⊆ U) :
    ∃ F : ProjectionPlane ≃ₜ ProjectionPlane,
      E.forest Finset.univ ⊆ F ⁻¹' interior (roundDisk (1,0) 1) ∧ F ⁻¹' roundDisk (1,0) 1 ⊆ U ∧
      ∀ t∈Icc (0:ℝ) 1, F (P₀.H.homeomorph 1 (D.shadow.curve t)) ≠ 0 ∧ F (E.shadow.curve t) ≠ 0 := by
  obtain ⟨ray,ok,co,start,free,at0,at1⟩ := MarkedPlane.ray_seam E.shadow.curve E.shadow.smooth (E.shadow.regular 0) E.shadow.periodic
  let g := fun t => P₀.H.homeomorph 1 (D.shadow.curve t)
  have only (t) (ht : t∈Icc (0:ℝ) 1) (eq : g t=E.shadow.curve 0) :=
    seam_only D iw ht ((P₀.H.homeomorph 1).injective (eq.trans P₀.seam.symm))
  have map0 := (show Tendsto C.f (𝓝 (0:ℝ)) (𝓝 0) by simpa only [C.zero] using (C.f.continuous.continuousAt (x:=0)).tendsto)
  have map1 := (show Tendsto C.f (𝓝 (1:ℝ)) (𝓝 1) by simpa only [C.one] using (C.f.continuous.continuousAt (x:=1)).tendsto)
  have g0 : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] 0, ok (g t) := by
    filter_upwards [(map0.eventually at0).filter_mono nhdsWithin_le_nhds,lo] with t okT eq
    change ok ((P₀.H.homeomorph 1) (D.shadow.curve t));rw [eq];exact okT
  have g1 : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] 1, ok (g t) := by
    filter_upwards [(map1.eventually at1).filter_mono nhdsWithin_le_nhds,hi] with t okT eq
    change ok ((P₀.H.homeomorph 1) (D.shadow.curve t));rw [eq];exact okT
  have aroundE := seam_trace_germ E.shadow.smooth.continuous.continuousOn (fun _ hx h => seam_only E iv hx h)
    (at0.filter_mono nhdsWithin_le_nhds) (at1.filter_mono nhdsWithin_le_nhds)
  have aroundD := seam_trace_germ ((P₀.H.homeomorph 1).continuous.comp D.shadow.smooth.continuous).continuousOn only g0 g1
  let A := g '' Icc 0 1 ∪ E.shadow.curve '' Icc 0 1
  have no : ∀ᶠ u in 𝓝 (0:ℝ), 0<u → ray u∉A := by
    have tend : Tendsto ray (𝓝 0) (𝓝 (E.shadow.curve 0)) := by simpa only [start] using (co.continuousAt (x:=0)).tendsto
    filter_upwards [tend.eventually aroundD,tend.eventually aroundE] with u d e pos mem
    exact free u pos (mem.elim d e)
  obtain ⟨ε,pos,small⟩ := Metric.mem_nhds_iff.mp no
  let γ := fun t : ℝ => ray ((ε/2)*t)
  have avoid (t) (ht : t∈Ioc (0:ℝ) 1) : γ t∉A := by
    have up := mul_le_mul_of_nonneg_left ht.2 (show 0≤ε/2 by positivity)
    have b : (ε/2)*t∈ball (0:ℝ) ε := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (half_pos pos).le ht.1.le)];linarith
    exact small b (mul_pos (half_pos pos) ht.1)
  have forestA : E.forest Finset.univ ⊆ A := by
    rintro x (root|edge)
    · exact Or.inr ⟨0,by norm_num,root.symm⟩
    · obtain ⟨k,_,t,ht,rfl⟩ := mem_iUnion₂.mp edge
      exact Or.inr ⟨t,⟨(E.prev_nonneg _).trans ht.1,ht.2.trans (E.shadow.inPeriod _).2.le⟩,rfl⟩
  obtain ⟨F,core,out,pole⟩ := roundNear_avoiding_pole uo (fun _ open_ inc => E.terminal_tree_disk ov term iv open_ inc)
    tree γ (co.comp (by fun_prop)).continuousOn (by change ray (_*0) ∈ _;rw [mul_zero,start];exact Or.inl rfl) avoid
    (fun h => avoid 1 (by norm_num) (forestA h))
  exact ⟨F,core,out,fun t ht => ⟨pole _ (Or.inl ⟨t,ht,rfl⟩),pole _ (Or.inr ⟨t,ht,rfl⟩)⟩⟩
end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Partial
