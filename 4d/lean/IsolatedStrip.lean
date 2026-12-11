import ActualStrip
import Mathlib.Topology.MetricSpace.Thickening
namespace KnotRemanence.Oriented.EdgeStrip
open Set Filter Topology Metric
open scoped ContDiff
noncomputable section

def periodicSet (U : Set ℝ) := {t : ℝ | ∃ j : ℤ, t+(j:ℝ) ∈ U}

theorem isOpen_periodicSet {U : Set ℝ} (h : IsOpen U) : IsOpen (periodicSet U) := by
  have eq : periodicSet U = ⋃ j : ℤ, (fun t : ℝ => t+(j:ℝ)) ⁻¹' U := by ext; simp [periodicSet]
  rw [eq]; exact isOpen_iUnion fun j => h.preimage (continuous_id.add continuous_const)

private theorem periodic_mem_self {U : Set ℝ} {t : ℝ} (h : t ∈ U) : t ∈ periodicSet U :=
  ⟨0,by simpa using h⟩

namespace Selected
variable {n : ℕ} {S : OneHole.PeriodicShadow n} (E : Selected S)

/-- The whole closed edge has a plane neighborhood meeting only prescribed
parameter neighborhoods of the edge and the two partner visits, modulo the period. -/
theorem isolate {U : Set ℝ} (uo : IsOpen U) (edge : E.core ⊆ U) (r : E.remote ∈ U) (o : E.other ∈ U) :
    ∃ V : Set Plane, IsOpen V ∧ S.curve '' E.core ⊆ V ∧
      ∀ t, S.curve t ∈ V → t ∈ periodicSet U := by
  let K := Icc (0:ℝ) 1 \ periodicSet U
  let V := (S.curve '' K)ᶜ
  have compact : IsCompact K := isCompact_Icc.diff (isOpen_periodicSet uo)
  refine ⟨V,(compact.image S.smooth.continuous).isClosed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    have helper (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) (he : S.curve x = S.curve s) : x ∈ U := by
      rcases E.core_fibers hs hx he.symm with h|⟨_,h⟩|⟨_,h⟩
      · exact h ▸ edge hs
      · exact h ▸ r
      · exact h ▸ o
    by_cases seam : t=1
    · subst t
      have ep : S.curve 1 = S.curve 0 := by simpa using S.periodic 0
      have h := helper 0 ⟨le_rfl,zero_lt_one⟩ (ep.symm.trans eq)
      exact ht.2 ⟨-1,by simpa using h⟩
    · exact ht.2 (periodic_mem_self (helper t ⟨ht.1.1,lt_of_le_of_ne ht.1.2 seam⟩ eq))
  · intro t h
    let τ := Int.fract t
    have per : S.curve τ = S.curve t := by
      simpa only [τ,Int.fract,mul_one] using S.periodic.sub_int_mul_eq (x := t) (⌊t⌋)
    have mem : τ ∈ periodicSet U := by
      by_contra n
      exact h ⟨τ,⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,n⟩,per⟩
    obtain ⟨k,hk⟩ := mem
    refine ⟨k-⌊t⌋,?_⟩
    convert hk using 1
    unfold τ Int.fract
    push_cast; ring

def box (r : ℝ) : Set Plane := Icc (E.a-r) (E.b+r) ×ˢ Icc (-r) r

theorem box_in_open {U : Set Plane} (uo : IsOpen U) (inc : E.core ×ˢ ({0}:Set ℝ) ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ E.box r ⊆ U := by
  obtain ⟨r,rp,inside⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open uo inc
  refine ⟨r,rp,fun p hp => inside ?_⟩
  let x := max E.a (min E.b p.1)
  have hx : x ∈ E.core := ⟨le_max_left _ _,max_le E.before.le (min_le_left _ _)⟩
  apply mem_cthickening_of_dist_le p (x,(0:ℝ)) r (E.core ×ˢ ({0}:Set ℝ)) ⟨hx,rfl⟩
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_le,abs_le]
  constructor
  · have h := hp.1
    change E.a-r ≤ p.1 ∧ p.1 ≤ E.b+r at h
    unfold x; rcases le_total E.b p.1 with t|t
    · rw [min_eq_left t,max_eq_right E.before.le]; constructor <;> linarith
    · rw [min_eq_right t]
      rcases le_total E.a p.1 with q|q
      · rw [max_eq_right q]; constructor <;> linarith
      · rw [max_eq_left q]; constructor <;> linarith
  · exact hp.2

/-- In a rectangle of positive width about the actual selected edge, these
three parameterized branches exhaust the full inverse image of the shadow.
The three alternatives retain the original traversal parameters modulo one. -/
structure CleanBox where
  k : ℝ
  sign : k=1 ∨ k= -1
  chart : OpenPartialHomeomorph Plane Plane
  width : ℝ
  positive : 0 < width
  inside : E.box width ⊆ chart.source
  smooth : ContDiff ℝ ∞ (chart : Plane → Plane)
  nondegenerate : ∀ p ∈ chart.source, jac chart p ≠ 0
  invSmooth : ∀ q ∈ chart.target, ContDiffAt ℝ ∞ (chart.symm : Plane → Plane) q
  axis : ∀ x, chart (x,0) = S.curve x
  left : ∀ u, chart (E.a,u) = S.curve (E.remote+u)
  right : ∀ u, chart (E.b,u) = S.curve (E.other+k*u)
  only : ∀ p ∈ E.box width, ∀ t : ℝ, S.curve t = chart p →
    (p.2=0 ∧ ∃ m : ℤ, t+(m:ℝ)=p.1) ∨
    (p.1=E.a ∧ ∃ m : ℤ, t+(m:ℝ)=E.remote+p.2) ∨
    (p.1=E.b ∧ ∃ m : ℤ, t+(m:ℝ)=E.other+k*p.2)

theorem clean_box : Nonempty E.CleanBox := by
  obtain ⟨k,C,sg,core,sm,nz,inv,axis,left,right⟩ := E.chart
  obtain ⟨w,wp,wide⟩ := E.box_in_open C.open_source core
  let U := Ioo (E.a-w) (E.b+w) ∪ Ioo (E.remote-w) (E.remote+w) ∪ Ioo (E.other-w) (E.other+w)
  have eu : E.core ⊆ U := fun x hx => Or.inl (Or.inl ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have ru : E.remote ∈ U := Or.inl (Or.inr ⟨by linarith,by linarith⟩)
  have ou : E.other ∈ U := Or.inr ⟨by linarith,by linarith⟩
  obtain ⟨V,vo,cover,exclude⟩ := E.isolate ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo) eu ru ou
  have memV : E.core ×ˢ ({0}:Set ℝ) ⊆ C ⁻¹' V := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl : y=0 := hy
    change C (x,0) ∈ V
    rw [axis]; exact cover ⟨x,hx,rfl⟩
  obtain ⟨d,dp,small⟩ := E.box_in_open (C.open_source.inter (vo.preimage sm.continuous))
    (subset_inter core memV)
  refine ⟨⟨k,sg,C,d,dp,fun p hp => (small hp).1,sm,nz,inv,axis,left,right,?_⟩⟩
  intro p hp t ht
  obtain ⟨m,hm⟩ := exclude t (ht.symm ▸ (small hp).2)
  let t' := t+(m:ℝ)
  have per : S.curve t' = C p := (by simpa [t'] using S.periodic.int_mul m t : S.curve t' = S.curve t).trans ht
  have h0 : p ∈ C.source := (small hp).1
  have inside_base {x : ℝ} (hx : x ∈ E.core) {y : ℝ} (hy : y ∈ Icc (-w) w) :
      (x,y) ∈ C.source := wide ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,hy⟩
  rcases hm with ((h|h)|h)
  · have hx : (t',0) ∈ C.source := wide ⟨⟨h.1.le,h.2.le⟩,by exact ⟨by linarith,wp.le⟩⟩
    have eq := C.injOn hx h0 ((axis t').trans per)
    exact Or.inl ⟨(congrArg Prod.snd eq).symm,⟨m,congrArg Prod.fst eq⟩⟩
  · have hy : t'-E.remote ∈ Icc (-w) w := ⟨by linarith [h.1],by linarith [h.2]⟩
    have hx := inside_base (left_mem_Icc.mpr E.before.le) hy
    have ev := left (t'-E.remote)
    rw [add_sub_cancel] at ev
    have eq := C.injOn hx h0 (ev.trans per)
    have y : t'-E.remote = p.2 := congrArg Prod.snd eq
    exact Or.inr (Or.inl ⟨(congrArg Prod.fst eq).symm,⟨m,by change t' = _; linarith⟩⟩)
  · have hy : k*(t'-E.other) ∈ Icc (-w) w := by
      change E.other-w < t' ∧ t' < E.other+w at h
      rcases sg with rfl|rfl <;> constructor <;> linarith [h.1,h.2]
    have hx := inside_base (right_mem_Icc.mpr E.before.le) hy
    have ev := right (k*(t'-E.other))
    have cancel : E.other + k*(k*(t'-E.other)) = t' := by rcases sg with rfl|rfl <;> ring
    rw [cancel] at ev
    have eq := C.injOn hx h0 (ev.trans per)
    have y : k*(t'-E.other) = p.2 := congrArg Prod.snd eq
    exact Or.inr (Or.inr ⟨(congrArg Prod.fst eq).symm,⟨m,by change t' = _; rw [←y,cancel]⟩⟩)
end Selected
end
end KnotRemanence.Oriented.EdgeStrip
